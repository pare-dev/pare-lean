import PareLean.Config
import PareLean.Directives
import PareLean.Report
import PareLean.Sha256
import PareLean.StrUtil
import PareLean.Verifier

namespace PareLean.Autofix

open PareLean.StrUtil

structure FixCandidate where
  ruleId : String
  declName : String
  line : Nat        -- 1-based line index
  col : Nat
  message : String
  replacement : Option String -- none = delete line, some s = replace line
  deriving Repr, BEq

structure FixFileResult where
  relPath : String
  originalSrc : String
  finalSrc : String
  applied : List FixCandidate := []
  rejected : List (FixCandidate × String) := []
  deriving Repr, BEq

private def normalizeLineEndings (s : String) : String :=
  String.intercalate "\n" ((s.splitOn "\r\n").map (fun l => l))

private def applyLineEdit (lines : Array String) (lineNum : Nat) (replacement : Option String) : String := Id.run do
  let idx := lineNum - 1
  let mut out : Array String := #[]
  for i in [0:lines.size] do
    if i == idx then
      match replacement with
      | none => continue
      | some rep => out := out.push rep
    else
      out := out.push lines[i]!
  return String.intercalate "\n" out.toList

private def leadingIndent (line : String) : String :=
  String.ofList (line.toList.takeWhile (fun c => c == ' ' || c == '\t'))

private def identOccursIn (ident text : String) : Bool := Id.run do
  let chars := text.toList.toArray
  let n := chars.size
  let mut i : Nat := 0
  while i < n do
    let c := chars[i]!
    if c.isAlpha || c == '_' then
      let start := i
      while i < n && (chars[i]!.isAlphanum || chars[i]! == '_' || chars[i]! == '\'') do
        i := i + 1
      let tok := String.ofList ((chars.extract start i).toList)
      if tok == ident then
        return true
    else
      i := i + 1
  return false

private def extractDeclHeader (trimmed : String) : Option String :=
  let parts := ((trimmed.split (fun c => c == ' ' || c == '\t')).toList.map (·.toString)).filter (fun s => !s.isEmpty)
  match parts with
  | "theorem" :: name :: _ => some name
  | "lemma" :: name :: _ => some name
  | "def" :: name :: _ => some name
  | "private" :: "theorem" :: name :: _ => some name
  | "private" :: "lemma" :: name :: _ => some name
  | "private" :: "def" :: name :: _ => some name
  | _ => none

def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Scan a Lean 4 source file for candidate proof-compression edits inside `by` blocks. -/
def findCandidates (src : String) : List FixCandidate := Id.run do
  let norm := normalizeLineEndings src
  let lines := (norm.splitOn "\n").toArray
  let n := lines.size
  let mut cands : Array FixCandidate := #[]
  let mut currentDecl : Option String := none
  let mut currentNamespace : String := ""
  let mut inByBlock : Bool := false

  for i in [0:n] do
    let raw := lines[i]!
    let trimmed := trimStr raw
    let lineNum := i + 1

    if trimmed.startsWith "namespace " then
      let ns := trimStr (dropStr trimmed 10)
      currentNamespace := if currentNamespace.isEmpty then ns else currentNamespace ++ "." ++ ns
      continue
    if trimmed.startsWith "end " || trimmed == "end" then
      currentNamespace := ""
      inByBlock := false
      currentDecl := none
      continue

    if !raw.startsWith " " && !raw.startsWith "\t" then
      if let some dName := extractDeclHeader trimmed then
        let fullName := if currentNamespace.isEmpty then dName else currentNamespace ++ "." ++ dName
        currentDecl := some fullName
        inByBlock := trimmed.endsWith ":= by" || hasSubstr trimmed ":= by "
        continue
      else if !trimmed.isEmpty && !trimmed.startsWith "--" then
        inByBlock := false
        currentDecl := none

    if !inByBlock then
      if trimmed == "by" || trimmed.endsWith ":= by" then
        inByBlock := true
      continue

    let some declName := currentDecl | continue
    if trimmed.isEmpty || trimmed.startsWith "--" then
      continue

    let indent := leadingIndent raw

    -- Collect remaining lines of this `by` block for liveness checks
    let mut restBlock := ""
    for j in [(i + 1):n] do
      let rj := lines[j]!
      if !(trimStr rj).isEmpty && !rj.startsWith " " && !rj.startsWith "\t" then
        break
      restBlock := restBlock ++ "\n" ++ rj

    -- 1. lean/noop-tactic: `skip`, trailing `done`, or duplicated consecutive tactic line
    if trimmed == "skip" || trimmed == "done" then
      cands := cands.push {
        ruleId := "lean/noop-tactic"
        declName := declName
        line := lineNum
        col := indent.length + 1
        message := s!"Redundant no-op tactic `{trimmed}`"
        replacement := none
      }
      continue
    if i > 0 && trimStr lines[i - 1]! == trimmed && !trimmed.startsWith "·" then
      cands := cands.push {
        ruleId := "lean/noop-tactic"
        declName := declName
        line := lineNum
        col := indent.length + 1
        message := s!"Duplicated consecutive tactic `{trimmed}`"
        replacement := none
      }
      continue

    -- 2. lean/dead-have: `have <h> ... := ...` where `<h>` is unused in restBlock
    if trimmed.startsWith "have " then
      let afterHave := trimStr (dropStr trimmed 5)
      let tokens := ((afterHave.split (fun c => c == ' ' || c == '\t' || c == ':')).toList.map (·.toString)).filter (fun s => !s.isEmpty)
      if let some hName := tokens.head? then
        if hName != "_" && hName != ":=" && !identOccursIn hName restBlock then
          cands := cands.push {
            ruleId := "lean/dead-have"
            declName := declName
            line := lineNum
            col := indent.length + 1
            message := s!"Unused `have {hName}` binding"
            replacement := none
          }
          continue

    -- 3. lean/unused-obtain-var: `obtain ⟨a, b⟩ := ...` or `rcases ... with ⟨a, b⟩`
    if (trimmed.startsWith "obtain " || trimmed.startsWith "rcases ") && hasSubstr trimmed "⟨" && hasSubstr trimmed "⟩" then
      match trimmed.splitOn "⟨" with
      | [beforeAng, afterAng] =>
        match afterAng.splitOn "⟩" with
        | [bindersStr, afterClose] =>
          let binders := (bindersStr.splitOn ",").map trimStr
          for bIdx in [0:binders.length] do
            let bVar := binders[bIdx]!
            if !bVar.isEmpty && bVar != "_" && !identOccursIn bVar restBlock then
              let newBinders := binders.zipIdx.map (fun (v, k) => if k == bIdx then "_" else v)
              let repLine := indent ++ beforeAng ++ "⟨" ++ String.intercalate ", " newBinders ++ "⟩" ++ afterClose
              cands := cands.push {
                ruleId := "lean/unused-obtain-var"
                declName := declName
                line := lineNum
                col := indent.length + 1
                message := s!"Unused binder `{bVar}` in obtain/rcases pattern"
                replacement := some repLine
              }
              break
        | _ => pure ()
      | _ => pure ()

    -- 4. lean/unused-simp-arg: `simp [a, b, ...]`
    if trimmed.startsWith "simp [" && hasSubstr trimmed "]" then
      match trimmed.splitOn "[" with
      | [beforeBr, afterBr] =>
        match afterBr.splitOn "]" with
        | [argsStr, afterClose] =>
          let args := (argsStr.splitOn ",").map trimStr |>.filter (fun s => !s.isEmpty)
          for aIdx in [0:args.length] do
            let argName := args[aIdx]!
            let remaining := args.zipIdx.filter (fun (_, k) => k != aIdx) |>.map Prod.fst
            let repLine :=
              if remaining.isEmpty then
                indent ++ "simp" ++ afterClose
              else
                indent ++ beforeBr ++ "[" ++ String.intercalate ", " remaining ++ "]" ++ afterClose
            cands := cands.push {
              ruleId := "lean/unused-simp-arg"
              declName := declName
              line := lineNum
              col := indent.length + 1
              message := s!"Potentially unused simp argument `{argName}`"
              replacement := some repLine
            }
        | _ => pure ()
      | _ => pure ()

    -- 5. lean/collapsible-block: `focus <tactic>` or redundant single-line `· <tactic>`
    if trimmed.startsWith "focus " then
      let inner := trimStr (dropStr trimmed 6)
      if !inner.isEmpty then
        cands := cands.push {
          ruleId := "lean/collapsible-block"
          declName := declName
          line := lineNum
          col := indent.length + 1
          message := "Collapsible single-line `focus` wrapper"
          replacement := some (indent ++ inner)
        }
    else if trimmed.startsWith "· " then
      let inner := trimStr (dropStr trimmed 2)
      if !inner.isEmpty && !hasSubstr restBlock "·" then
        cands := cands.push {
          ruleId := "lean/collapsible-block"
          declName := declName
          line := lineNum
          col := indent.length + 1
          message := "Collapsible single-goal `·` wrapper"
          replacement := some (indent ++ inner)
        }

  return cands.toList

private def isSuppressedByDirective (fd : Directives.FileDirectives) (c : FixCandidate) : Bool :=
  fd.directives.any fun d =>
    d.rules.any (fun p => Directives.ruleMatches p c.ruleId) &&
    (d.action == .fileIgnore ||
     (d.action == .ignore && d.line == c.line) ||
     (d.action == .ignoreNextLine && d.line + 1 == c.line))

private def isSelected (selectPatterns ignorePatterns : List String) (ruleId : String) : Bool :=
  let sel := selectPatterns.isEmpty || selectPatterns.any (fun p => Directives.ruleMatches p ruleId)
  let ign := ignorePatterns.any (fun p => Directives.ruleMatches p ruleId)
  sel && !ign

/-- Verify and apply proof-compression candidates for a single file, gating every edit
    through isolated Lean 4 kernel re-elaboration (`Verifier.verifyEdit`). -/
def fixFile (cfg : Config.Config) (relPath src : String)
    (selectPatterns : List String := []) (ignorePatterns : List String := []) : IO FixFileResult := do
  let norm := normalizeLineEndings src
  let fd := Directives.scanFile norm
  let allCands := findCandidates norm
  let mut currentSrc := norm
  let mut applied : List FixCandidate := []
  let mut rejected : List (FixCandidate × String) := []
  let mut lineDelta : Int := 0
  let mut modifiedOrigLines : Array Nat := #[]

  for c in allCands do
    if !isSelected selectPatterns ignorePatterns c.ruleId then
      continue
    if isSuppressedByDirective fd c then
      continue
    if modifiedOrigLines.contains c.line then
      continue
    let adjLineNat : Nat := Int.toNat (Int.ofNat c.line + lineDelta)
    if adjLineNat == 0 then
      continue
    let curLines := (currentSrc.splitOn "\n").toArray
    if adjLineNat > curLines.size then
      continue
    let proposedSrc := applyLineEdit curLines adjLineNat c.replacement
    match ← Verifier.verifyEdit currentSrc proposedSrc relPath c.declName cfg.leanExt.maxProbeHeartbeats with
    | .accepted =>
      currentSrc := proposedSrc
      applied := applied ++ [c]
      modifiedOrigLines := modifiedOrigLines.push c.line
      if c.replacement.isNone then
        lineDelta := lineDelta - 1
    | .rejected reason diags =>
      let detail := if diags.isEmpty then reason else reason ++ ": " ++ String.intercalate "; " diags
      rejected := rejected ++ [(c, detail)]

  return {
    relPath := relPath
    originalSrc := norm
    finalSrc := currentSrc
    applied := applied
    rejected := rejected
  }

/-- Generate a deterministic unified diff between original and final file contents. -/
def unifiedDiff (relPath origSrc finalSrc : String) : String := Id.run do
  if origSrc == finalSrc then
    return ""
  let origLines := (origSrc.splitOn "\n").toArray
  let finalLines := (finalSrc.splitOn "\n").toArray
  let mut out : Array String := #[
    s!"--- a/{relPath}",
    s!"+++ b/{relPath}"
  ]
  let maxLen := max origLines.size finalLines.size
  for i in [0:maxLen] do
    let o := if i < origLines.size then some origLines[i]! else none
    let f := if i < finalLines.size then some finalLines[i]! else none
    if o != f then
      out := out.push s!"@@ -{i + 1},1 +{i + 1},1 @@"
      if let some ol := o then
        out := out.push s!"-{ol}"
      if let some fl := f then
        out := out.push s!"+{fl}"
  return String.intercalate "\n" out.toList ++ "\n"

end PareLean.Autofix
