import PareLean.Config
import PareLean.Report
import PareLean.StrUtil

namespace PareLean.Directives

open PareLean.StrUtil

inductive Action where
  | ignore
  | ignoreNextLine
  | disable
  | enable
  | fileIgnore
  deriving Repr, BEq, DecidableEq

structure Directive where
  line : Nat
  action : Action
  rules : List String
  reason : Option String
  deriving Repr, BEq

structure FileDirectives where
  directives : List Directive := []
  inlineBlocks : List String := []
  deriving Repr, BEq

/-- Check whether a rule pattern (e.g. `dag/*` or `dedup/exact-ast-clone`) matches `ruleId`. -/
def ruleMatches (pat ruleId : String) : Bool :=
  if pat.endsWith "/*" then
    let ns := dropEndStr pat 1 -- includes trailing "/"
    ruleId.startsWith ns
  else
    pat == ruleId

/-- Extract only real Lean 4 line comments (`-- ...`), ignoring string literals
    and arbitrarily nested block comments (`/- ... -/`, `/-- ... -/`, `/-! ... -/`). -/
def extractLineComments (src : String) : List (Nat × String) := Id.run do
  let chars := src.toList.toArray
  let n := chars.size
  let mut i : Nat := 0
  let mut line : Nat := 1
  let mut inStr : Bool := false
  let mut escaped : Bool := false
  let mut blockDepth : Nat := 0
  let mut out : Array (Nat × String) := #[]

  while i < n do
    let c := chars[i]!
    if inStr then
      if escaped then
        escaped := false
      else if c == '\\' then
        escaped := true
      else if c == '"' then
        inStr := false
      if c == '\n' then
        line := line + 1
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && i + 1 < n && chars[i + 1]! == '-' then
        blockDepth := blockDepth + 1
        i := i + 2
      else if c == '-' && i + 1 < n && chars[i + 1]! == '/' then
        blockDepth := blockDepth - 1
        i := i + 2
      else
        if c == '\n' then
          line := line + 1
        i := i + 1
    else
      if c == '"' then
        inStr := true
        i := i + 1
      else if c == '/' && i + 1 < n && chars[i + 1]! == '-' then
        blockDepth := 1
        i := i + 2
      else if c == '-' && i + 1 < n && chars[i + 1]! == '-' then
        let startLine := line
        i := i + 2
        let mut body := ""
        while i < n && chars[i]! != '\n' do
          if chars[i]! != '\r' then
            body := body.push chars[i]!
          i := i + 1
        out := out.push (startLine, body)
      else
        if c == '\n' then
          line := line + 1
        i := i + 1
  return out.toList

private def parseAction : String → Option Action
  | "ignore" => some .ignore
  | "ignore-next-line" => some .ignoreNextLine
  | "disable" => some .disable
  | "enable" => some .enable
  | "file-ignore" => some .fileIgnore
  | _ => none

private def isValidRulePat (p : String) : Bool :=
  match p.splitOn "/" with
  | [ns, slug] => !ns.isEmpty && !slug.isEmpty
  | _ => false

/-- Parse a single line comment body (text after `--`) as a `pare:` directive. -/
def parseDirectiveLine (lineNum : Nat) (commentBody : String) : Option Directive := do
  let t := trimStr commentBody
  if !t.startsWith "pare:" then
    none
  let rest := trimStr (dropStr t 5)
  -- Split optional `-- <reason>`
  let (lhs, reasonOpt) :=
    match rest.splitOn " --" with
    | [] => (rest, none)
    | [only] => (trimStr only, none)
    | head :: tail =>
      let rsn := trimStr (String.intercalate " --" tail)
      if rsn.isEmpty then (trimStr head, none) else (trimStr head, some rsn)
  -- Split action and rule list
  let parts := ((lhs.split (fun c => c == ' ' || c == '\t')).toList.map (·.toString)).filter (fun s => !s.isEmpty)
  match parts with
  | actionStr :: ruleTokens =>
    let action ← parseAction actionStr
    let joinedRules := String.intercalate " " ruleTokens
    let rules := (joinedRules.splitOn ",").map trimStr |>.filter (fun s => !s.isEmpty)
    if rules.isEmpty || !rules.all isValidRulePat then
      none
    some { line := lineNum, action := action, rules := rules, reason := reasonOpt }
  | _ => none

/-- Scan a Lean 4 source file for all real `-- pare:` directives and `-- /// pare` metadata blocks. -/
def scanFile (src : String) : FileDirectives := Id.run do
  let comments := extractLineComments src
  let mut directives : Array Directive := #[]
  let mut blocks : Array String := #[]
  let mut inBlock := false
  let mut blockLines : Array String := #[]

  for (lineNum, body) in comments do
    let trimmed := trimStr body
    if inBlock then
      if trimmed == "///" then
        blocks := blocks.push (String.intercalate "\n" blockLines.toList)
        blockLines := #[]
        inBlock := false
      else
        -- Strip single leading space if present
        let content := if body.startsWith " " then dropStr body 1 else body
        blockLines := blockLines.push content
    else
      if trimmed == "/// pare" then
        inBlock := true
        blockLines := #[]
      else if let some d := parseDirectiveLine lineNum body then
        directives := directives.push d

  return { directives := directives.toList, inlineBlocks := blocks.toList }

private def findMatchingDirective (dirs : List Directive) (ruleId : String) (line : Nat) : Option Directive := Id.run do
  -- 1. file-ignore
  for d in dirs do
    if d.action == .fileIgnore && d.rules.any (fun p => ruleMatches p ruleId) then
      return some d
  -- 2. ignore on same line, or ignore-next-line on previous line
  for d in dirs do
    if d.rules.any (fun p => ruleMatches p ruleId) then
      if d.action == .ignore && d.line == line then
        return some d
      if d.action == .ignoreNextLine && d.line + 1 == line then
        return some d
  -- 3. disable / enable range
  let mut activeDisable : Option Directive := none
  for d in dirs do
    if d.line <= line && d.rules.any (fun p => ruleMatches p ruleId) then
      if d.action == .disable then
        activeDisable := some d
      else if d.action == .enable then
        activeDisable := none
  return activeDisable

private def applyRuleLevelOverride (cfg : Config.Config) (d : Report.Diagnostic) : Option Report.Diagnostic :=
  match cfg.getRuleLevel d.ruleId with
  | none => some d
  | some .off => none
  | some .error => some { d with severity := .error, strength := .hard }
  | some .warn => some { d with severity := .warning, strength := .strong }
  | some .note => some { d with severity := .note, strength := .weak }

/-- Compute effective config for a file after applying any inline `/// pare` blocks
    while strictly preserving `[governance]` locks. -/
def effectiveConfig (base : Config.Config) (fd : FileDirectives) : Except String Config.Config := do
  if base.governance.inlineConfig == .forbid then
    return base
  let mut cfg := base
  for blk in fd.inlineBlocks do
    cfg ← Config.applyInlineBlock cfg blk
  return cfg

/-- Apply inline config overrides, `[governance]` locks, and Never-Silent Suppression Visibility
    to diagnostics for a single file. -/
def applySuppressions (base : Config.Config) (fd : FileDirectives) (diags : List Report.Diagnostic) : Except String (List Report.Diagnostic) := do
  let cfg ← effectiveConfig base fd
  let mut out : Array Report.Diagnostic := #[]
  for d0 in diags do
    match applyRuleLevelOverride cfg d0 with
    | none => continue
    | some d =>
      match findMatchingDirective fd.directives d.ruleId d.line with
      | none =>
        out := out.push d
      | some dir =>
        if cfg.governance.forbidInlineSuppressions then
          out := out.push { d with
            severity := .error
            strength := .hard
            suppressed := false
            suppressionReason := none
          }
        else
          match dir.reason with
          | none =>
            if cfg.governance.requireSuppressionReason then
              out := out.push { d with
                severity := .error
                strength := .hard
                suppressed := true
                suppressionReason := none
              }
            else
              out := out.push { d with
                severity := .warning
                strength := .strong
                suppressed := true
                suppressionReason := none
              }
          | some rsn =>
            out := out.push { d with
              severity := .note
              strength := .weak
              suppressed := true
              suppressionReason := some rsn
            }
  return out.toList

end PareLean.Directives
