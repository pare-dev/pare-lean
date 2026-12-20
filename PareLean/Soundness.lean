import PareLean.Config
import PareLean.Report
import PareLean.Sha256

namespace PareLean.Soundness

inductive TokKind where
  | ident
  | number
  | op
  | punct
  deriving Repr, BEq, DecidableEq, Inhabited

structure Token where
  line : Nat
  col : Nat
  kind : TokKind
  text : String
  deriving Repr, BEq, Inhabited

private def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

def isIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '\'' || c == '!' || c == '?'

/-- Lexically tokenize Lean 4 code, skipping string literals, char literals,
    nested `/- ... -/` block comments (including `/-- ... -/` docstrings),
    and `-- ...` line comments. -/
def tokenize (src : String) : Array Token := Id.run do
  let chars := src.toList.toArray
  let n := chars.size
  let mut i : Nat := 0
  let mut line : Nat := 1
  let mut col : Nat := 1
  let mut blockDepth : Nat := 0
  let mut inLineComment : Bool := false
  let mut inStr : Bool := false
  let mut escaped : Bool := false
  let mut toks : Array Token := #[]

  while i < n do
    let c := chars[i]!
    if inLineComment then
      if c == '\n' then
        inLineComment := false
        line := line + 1
        col := 1
      else
        col := col + 1
      i := i + 1
    else if inStr then
      if escaped then
        escaped := false
      else if c == '\\' then
        escaped := true
      else if c == '"' then
        inStr := false
      if c == '\n' then
        line := line + 1
        col := 1
      else
        col := col + 1
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && i + 1 < n && chars[i + 1]! == '-' then
        blockDepth := blockDepth + 1
        i := i + 2
        col := col + 2
      else if c == '-' && i + 1 < n && chars[i + 1]! == '/' then
        blockDepth := blockDepth - 1
        i := i + 2
        col := col + 2
      else
        if c == '\n' then
          line := line + 1
          col := 1
        else
          col := col + 1
        i := i + 1
    else
      if c == ' ' || c == '\t' || c == '\r' then
        i := i + 1
        col := col + 1
      else if c == '\n' then
        i := i + 1
        line := line + 1
        col := 1
      else if c == '"' then
        inStr := true
        i := i + 1
        col := col + 1
      else if c == '\'' && i + 2 < n && (chars[i + 2]! == '\'' || (chars[i + 1]! == '\\' && i + 3 < n && chars[i + 3]! == '\'')) then
        -- Skip char literal like 'a' or '\''
        if chars[i + 1]! == '\\' then
          i := i + 4
          col := col + 4
        else
          i := i + 3
          col := col + 3
      else if c == '/' && i + 1 < n && chars[i + 1]! == '-' then
        blockDepth := 1
        i := i + 2
        col := col + 2
      else if c == '-' && i + 1 < n && chars[i + 1]! == '-' then
        inLineComment := true
        i := i + 2
        col := col + 2
      else if isIdentStart c then
        let start := i
        let startCol := col
        while i < n && isIdentCont chars[i]! do
          i := i + 1
          col := col + 1
        let text := String.ofList ((chars.extract start i).toList)
        toks := toks.push { line := line, col := startCol, kind := .ident, text := text }
      else if c.isDigit then
        let start := i
        let startCol := col
        while i < n && (chars[i]!.isDigit || chars[i]! == '_') do
          i := i + 1
          col := col + 1
        let text := String.ofList ((chars.extract start i).toList)
        toks := toks.push { line := line, col := startCol, kind := .number, text := text }
      else if c == '@' && i + 1 < n && chars[i + 1]! == '[' then
        toks := toks.push { line := line, col := col, kind := .punct, text := "@[" }
        i := i + 2
        col := col + 2
      else if c == ':' && i + 1 < n && chars[i + 1]! == '=' then
        toks := toks.push { line := line, col := col, kind := .op, text := ":=" }
        i := i + 2
        col := col + 2
      else if c == '=' && i + 1 < n && chars[i + 1]! == '=' then
        toks := toks.push { line := line, col := col, kind := .op, text := "==" }
        i := i + 2
        col := col + 2
      else if c == '-' && i + 1 < n && chars[i + 1]! == '>' then
        toks := toks.push { line := line, col := col, kind := .op, text := "->" }
        i := i + 2
        col := col + 2
      else if c == '→' then
        toks := toks.push { line := line, col := col, kind := .op, text := "→" }
        i := i + 1
        col := col + 1
      else
        toks := toks.push { line := line, col := col, kind := .punct, text := String.singleton c }
        i := i + 1
        col := col + 1
  return toks

private def isArrow (t : Token) : Bool :=
  t.text == "→" || t.text == "->"

/-- Check a single theorem/lemma signature slice (tokens after `:` up to `:=` or `where`)
    for vacuous `False` hypothesis or `True` goal. -/
private def checkTheoremSig (relPath thmName : String) (sigLine sigCol : Nat) (sigToks : Array Token) : Option Report.Diagnostic := Id.run do
  let m := sigToks.size
  if m == 0 then
    return none
  -- Check for `False → ...` or `(_ : False)` hypothesis
  for k in [0:m] do
    let tk := sigToks[k]!
    if tk.kind == .ident && tk.text == "False" then
      let followedByArrow := k + 1 < m && isArrow sigToks[k + 1]!
      let insideBinder := k > 0 && sigToks[k - 1]!.text == ":" && k + 1 < m && (sigToks[k + 1]!.text == ")" || sigToks[k + 1]!.text == "]")
      if followedByArrow || insideBinder then
        return some {
          ruleId := "hygiene/tautological-check"
          severity := .error
          strength := .hard
          file := relPath
          line := sigLine
          col := sigCol
          message := s!"Vacuous False hypothesis in theorem `{thmName}`"
          fingerprint := Sha256.fingerprint "hygiene/tautological-check" relPath s!"vacuous-false:{thmName}"
          hint := some "Remove the vacuous False hypothesis or prove a non-trivial statement"
        }
  -- Check for `True` goal (entire signature is `True` or ends with `→ True` / `-> True`)
  let lastTok := sigToks[m - 1]!
  if lastTok.kind == .ident && lastTok.text == "True" then
    let isVacuousGoal := m == 1 || (m >= 2 && isArrow sigToks[m - 2]!)
    if isVacuousGoal then
      return some {
        ruleId := "hygiene/tautological-check"
        severity := .error
        strength := .hard
        file := relPath
        line := sigLine
        col := sigCol
        message := s!"Vacuous True goal in theorem `{thmName}`"
        fingerprint := Sha256.fingerprint "hygiene/tautological-check" relPath s!"vacuous-true:{thmName}"
        hint := some "Replace the trivial True goal with a meaningful proposition"
      }
  return none

/-- Run `lean/silenced-non-validity` and `hygiene/tautological-check` on a single Lean 4 file. -/
def checkFile (cfg : Config.Config) (relPath src : String) : List Report.Diagnostic := Id.run do
  let toks := tokenize src
  let n := toks.size
  let mut diags : Array Report.Diagnostic := #[]
  let mut i : Nat := 0

  while i < n do
    let t := toks[i]!

    -- 1. lean/silenced-non-validity: sorry, admit, sorryAx
    if t.kind == .ident && (t.text == "sorry" || t.text == "admit" || t.text == "sorryAx") then
      diags := diags.push {
        ruleId := "lean/silenced-non-validity"
        severity := .error
        strength := .hard
        file := relPath
        line := t.line
        col := t.col
        message := s!"Unsound placeholder `{t.text}` found"
        fingerprint := Sha256.fingerprint "lean/silenced-non-validity" relPath s!"{t.text}:{t.line}:{t.col}"
        hint := some s!"Complete the proof instead of using `{t.text}`"
      }

    -- 2. lean/silenced-non-validity: custom non-whitelisted axiom
    if t.kind == .ident && t.text == "axiom" && i + 1 < n && toks[i + 1]!.kind == .ident then
      let axName := toks[i + 1]!.text
      if !cfg.leanExt.allowAxioms.contains axName then
        diags := diags.push {
          ruleId := "lean/silenced-non-validity"
          severity := .error
          strength := .hard
          file := relPath
          line := t.line
          col := t.col
          message := s!"Non-whitelisted custom axiom `{axName}` declared"
          fingerprint := Sha256.fingerprint "lean/silenced-non-validity" relPath s!"axiom:{axName}"
          hint := some "Prove this as a theorem or explicitly allow it in [languages.lean.ext].allow_axioms"
        }

    -- 3. lean/silenced-non-validity: @[implemented_by ...] / @[extern ...]
    if t.kind == .punct && t.text == "@[" && i + 1 < n && toks[i + 1]!.kind == .ident then
      let attr := toks[i + 1]!.text
      if attr == "implemented_by" || attr == "extern" then
        diags := diags.push {
          ruleId := "lean/silenced-non-validity"
          severity := .error
          strength := .hard
          file := relPath
          line := t.line
          col := t.col
          message := s!"Soundness-bypassing attribute `@[{attr} ...]` found"
          fingerprint := Sha256.fingerprint "lean/silenced-non-validity" relPath s!"attr:{attr}:{t.line}"
          hint := some s!"Avoid `@[{attr}]` or justify with `-- pare: ignore lean/silenced-non-validity -- <reason>`"
        }

    -- 4. hygiene/tautological-check: vacuous theorem/lemma signatures
    if t.kind == .ident && (t.text == "theorem" || t.text == "lemma") && i + 1 < n && toks[i + 1]!.kind == .ident then
      let thmName := toks[i + 1]!.text
      -- Scan forward to find top-level `:` (at binder depth 0), then collect tokens until `:=` or `where`
      let mut j := i + 2
      let mut depth : Nat := 0
      let mut foundColon := false
      while j < n do
        let tj := toks[j]!
        if tj.text == "(" || tj.text == "[" || tj.text == "{" then
          depth := depth + 1
        else if (tj.text == ")" || tj.text == "]" || tj.text == "}") && depth > 0 then
          depth := depth - 1
        else if depth == 0 && tj.text == ":" then
          foundColon := true
          j := j + 1
          break
        else if depth == 0 && (tj.text == ":=" || tj.text == "where") then
          break
        j := j + 1
      if foundColon then
        let mut sigToks : Array Token := #[]
        while j < n do
          let tj := toks[j]!
          if tj.text == ":=" || tj.text == "where" then
            break
          sigToks := sigToks.push tj
          j := j + 1
        if let some d := checkTheoremSig relPath thmName t.line t.col sigToks then
          diags := diags.push d

    -- 5. hygiene/tautological-check: self-comparison (x == x) or constant comparison (1 == 1, true == true)
    if t.kind == .op && t.text == "==" && i > 0 && i + 1 < n then
      let lhs := toks[i - 1]!
      let rhs := toks[i + 1]!
      let isSimpleAtom (tk : Token) : Bool :=
        tk.kind == .ident || tk.kind == .number
      if isSimpleAtom lhs && isSimpleAtom rhs && lhs.text == rhs.text then
        diags := diags.push {
          ruleId := "hygiene/tautological-check"
          severity := .error
          strength := .hard
          file := relPath
          line := t.line
          col := lhs.col
          message := s!"Tautological comparison `{lhs.text} == {rhs.text}`"
          fingerprint := Sha256.fingerprint "hygiene/tautological-check" relPath s!"eq:{lhs.text}=={rhs.text}:{t.line}"
          hint := some "Compare distinct values instead of a tautological self-comparison"
        }

    -- 6. hygiene/tautological-check: always-true assertion (`assert True` / `assert! true`)
    if t.kind == .ident && (t.text == "assert" || t.text == "assert!") && i + 1 < n then
      let nxt := toks[i + 1]!
      if nxt.kind == .ident && (nxt.text == "True" || nxt.text == "true") then
        diags := diags.push {
          ruleId := "hygiene/tautological-check"
          severity := .error
          strength := .hard
          file := relPath
          line := t.line
          col := t.col
          message := s!"Always-true assertion `{t.text} {nxt.text}`"
          fingerprint := Sha256.fingerprint "hygiene/tautological-check" relPath s!"assert-true:{t.line}"
          hint := some "Assert a meaningful condition"
        }

    i := i + 1

  return diags.toList

end PareLean.Soundness
