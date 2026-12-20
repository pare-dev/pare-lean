import PareLean.StrUtil

namespace PareLean.Config

open PareLean.StrUtil

inductive InlineConfigMode where
  | allow
  | warn
  | forbid
  deriving Repr, BEq, DecidableEq

inductive Preset where
  | default
  | strict
  deriving Repr, BEq, DecidableEq

inductive RuleLevel where
  | error
  | warn
  | note
  | off
  deriving Repr, BEq, DecidableEq

structure GovernanceConfig where
  inlineConfig : InlineConfigMode := .allow
  forbidInlineSuppressions : Bool := false
  requireSuppressionReason : Bool := false
  deriving Repr, BEq

structure ProjectConfig where
  preset : Preset := .default
  includeDirs : List String := []
  excludeDirs : List String := []
  baseline : Option String := none
  deriving Repr, BEq

structure LeanExtConfig where
  allowAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]
  maxProbeHeartbeats : Nat := 20000
  deriving Repr, BEq

structure DagConfig where
  layers : List String := []
  maxTransitiveImports : Nat := 25
  deriving Repr, BEq

structure DedupConfig where
  minStatements : Nat := 32
  burstThreshold : Nat := 10
  ignoreSymbols : List String := ["main"]
  deriving Repr, BEq

structure Config where
  version : Nat := 1
  project : ProjectConfig := {}
  governance : GovernanceConfig := {}
  dag : DagConfig := {}
  dedup : DedupConfig := {}
  leanExt : LeanExtConfig := {}
  ruleOverrides : List (String × RuleLevel) := []
  deriving Repr, BEq

def Config.default : Config := {}

def Config.getRuleLevel (cfg : Config) (ruleId : String) : Option RuleLevel :=
  match cfg.ruleOverrides.reverse.find? (fun p => p.1 == ruleId) with
  | some (_, lvl) => some lvl
  | none => none

private def stripComment (line : String) : String := Id.run do
  let mut inStr := false
  let mut escaped := false
  let mut out := ""
  for c in line.toList do
    if inStr then
      out := out.push c
      if escaped then
        escaped := false
      else if c == '\\' then
        escaped := true
      else if c == '"' then
        inStr := false
    else
      if c == '#' then
        break
      else if c == '"' then
        inStr := true
        out := out.push c
      else
        out := out.push c
  return out

private def parseQuotedString (s : String) : Except String String := do
  let t := trimStr s
  if !t.startsWith "\"" || !t.endsWith "\"" || t.length < 2 then
    throw s!"expected quoted string, got: {t}"
  let inner := dropEndStr (dropStr t 1) 1
  let mut out := ""
  let mut escaped := false
  for c in inner.toList do
    if escaped then
      match c with
      | 'n' => out := out.push '\n'
      | 't' => out := out.push '\t'
      | 'r' => out := out.push '\r'
      | '"' => out := out.push '"'
      | '\\' => out := out.push '\\'
      | other => out := out.push other
      escaped := false
    else if c == '\\' then
      escaped := true
    else
      out := out.push c
  if escaped then
    throw s!"unterminated escape in string: {t}"
  return out

private def parseBool (s : String) : Except String Bool :=
  match trimStr s with
  | "true" => return true
  | "false" => return false
  | other => throw s!"expected boolean, got: {other}"

private def parseNat (s : String) : Except String Nat :=
  match (trimStr s).toNat? with
  | some n => return n
  | none => throw s!"expected non-negative integer, got: {trimStr s}"

private def parseStringArray (s : String) : Except String (List String) := do
  let t := trimStr s
  if !t.startsWith "[" || !t.endsWith "]" then
    throw s!"expected array, got: {t}"
  let inner := trimStr (dropEndStr (dropStr t 1) 1)
  if inner.isEmpty then
    return []
  let mut items : List String := []
  let mut cur := ""
  let mut inStr := false
  let mut escaped := false
  for c in inner.toList do
    if inStr then
      cur := cur.push c
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then inStr := false
    else
      if c == '"' then
        inStr := true
        cur := cur.push c
      else if c == ',' then
        if !(trimStr cur).isEmpty then
          items := items ++ [← parseQuotedString cur]
        cur := ""
      else
        cur := cur.push c
  if !(trimStr cur).isEmpty then
    items := items ++ [← parseQuotedString cur]
  return items

private def parseRuleLevel (s : String) : Except String RuleLevel := do
  let v ← parseQuotedString s
  match v with
  | "error" => return .error
  | "warn" => return .warn
  | "note" => return .note
  | "off" => return .off
  | other => throw s!"invalid rule level: {other}"

private def parseInlineConfigMode (s : String) : Except String InlineConfigMode := do
  let v ← parseQuotedString s
  match v with
  | "allow" => return .allow
  | "warn" => return .warn
  | "forbid" => return .forbid
  | other => throw s!"invalid governance.inline_config: {other}"

private def parsePreset (s : String) : Except String Preset := do
  let v ← parseQuotedString s
  match v with
  | "default" => return .default
  | "strict" => return .strict
  | other => throw s!"invalid project.preset: {other}"

private def isIgnoredSection (sec : String) : Bool :=
  sec == "rules.coverage" ||
  sec.startsWith "rules.coverage." ||
  (sec.startsWith "languages." && !sec.startsWith "languages.lean")

private def splitKeyVal (line : String) : Option (String × String) := Id.run do
  let mut idx : Nat := 0
  let chars := line.toList
  for c in chars do
    if c == '=' then
      let k := trimStr (String.ofList (chars.take idx))
      let v := trimStr (String.ofList (chars.drop (idx + 1)))
      return some (k, v)
    idx := idx + 1
  return none

private def applyEntry (cfg : Config) (sec key val : String) (allowGovernance : Bool) : Except String Config := do
  if isIgnoredSection sec then
    return cfg
  match sec with
  | "" =>
    match key with
    | "version" =>
      let v ← parseNat val
      if v != 1 then throw s!"unsupported pare.toml version: {v}"
      return { cfg with version := v }
    | "extend" => return cfg
    | other => throw s!"unknown top-level key: {other}"
  | "project" =>
    match key with
    | "preset" => return { cfg with project := { cfg.project with preset := ← parsePreset val } }
    | "include" => return { cfg with project := { cfg.project with includeDirs := ← parseStringArray val } }
    | "exclude" => return { cfg with project := { cfg.project with excludeDirs := ← parseStringArray val } }
    | "baseline" => return { cfg with project := { cfg.project with baseline := some (← parseQuotedString val) } }
    | other => throw s!"unknown [project] key: {other}"
  | "governance" =>
    if !allowGovernance then
      -- Immutable governance lock: inline blocks cannot modify [governance]
      return cfg
    match key with
    | "inline_config" =>
      return { cfg with governance := { cfg.governance with inlineConfig := ← parseInlineConfigMode val } }
    | "forbid_inline_suppressions" =>
      return { cfg with governance := { cfg.governance with forbidInlineSuppressions := ← parseBool val } }
    | "require_suppression_reason" =>
      return { cfg with governance := { cfg.governance with requireSuppressionReason := ← parseBool val } }
    | other => throw s!"unknown [governance] key: {other}"
  | "rules.dag" =>
    match key with
    | "layers" =>
      return { cfg with dag := { cfg.dag with layers := ← parseStringArray val } }
    | "max_transitive_imports" =>
      return { cfg with dag := { cfg.dag with maxTransitiveImports := ← parseNat val } }
    | _ =>
      if (trimStr val).startsWith "\"" then
        match parseRuleLevel val with
        | .ok lvl =>
          return { cfg with ruleOverrides := cfg.ruleOverrides ++ [("dag/" ++ key, lvl)] }
        | .error _ => return cfg
      else
        return cfg
  | "rules.dedup" =>
    match key with
    | "min_statements" | "min_tokens" =>
      return { cfg with dedup := { cfg.dedup with minStatements := ← parseNat val } }
    | "burst_threshold" =>
      return { cfg with dedup := { cfg.dedup with burstThreshold := ← parseNat val } }
    | "ignore_symbols" =>
      return { cfg with dedup := { cfg.dedup with ignoreSymbols := ← parseStringArray val } }
    | _ =>
      if (trimStr val).startsWith "\"" then
        match parseRuleLevel val with
        | .ok lvl =>
          return { cfg with ruleOverrides := cfg.ruleOverrides ++ [("dedup/" ++ key, lvl)] }
        | .error _ => return cfg
      else
        return cfg
  | "rules.hygiene" =>
    let ns := dropStr sec 6 -- strip "rules."
    -- Accept numeric/string/array tuning knobs or rule severity overrides
    if (trimStr val).startsWith "\"" then
      match parseRuleLevel val with
      | .ok lvl =>
        let ruleId := ns ++ "/" ++ key
        return { cfg with ruleOverrides := cfg.ruleOverrides ++ [(ruleId, lvl)] }
      | .error _ =>
        -- e.g. method_mode = "scan"
        return cfg
    else
      return cfg
  | "languages.lean.ext" =>
    match key with
    | "allow_axioms" =>
      return { cfg with leanExt := { cfg.leanExt with allowAxioms := ← parseStringArray val } }
    | "max_probe_heartbeats" =>
      return { cfg with leanExt := { cfg.leanExt with maxProbeHeartbeats := ← parseNat val } }
    | _ =>
      if (trimStr val).startsWith "\"" then
        let lvl ← parseRuleLevel val
        let ruleId := "lean/" ++ key
        return { cfg with ruleOverrides := cfg.ruleOverrides ++ [(ruleId, lvl)] }
      else
        return cfg
  | "languages.lean.rules.dag" | "languages.lean.rules.dedup" | "languages.lean.rules.hygiene" =>
    let ns := dropStr sec 21 -- strip "languages.lean.rules."
    if (trimStr val).startsWith "\"" then
      match parseRuleLevel val with
      | .ok lvl =>
        let ruleId := ns ++ "/" ++ key
        return { cfg with ruleOverrides := cfg.ruleOverrides ++ [(ruleId, lvl)] }
      | .error _ => return cfg
    else
      return cfg
  | other =>
    throw s!"unknown config section: [{other}]"

def parseTomlWithBase (content : String) (base : Config) (allowGovernance : Bool) : Except String Config := do
  let mut cfg := base
  let mut currentSec := ""
  let lines := content.splitOn "\n"
  for rawLine in lines do
    let line := trimStr (stripComment rawLine)
    if line.isEmpty then
      continue
    if line.startsWith "[" && line.endsWith "]" then
      currentSec := trimStr (dropEndStr (dropStr line 1) 1)
    else
      match splitKeyVal line with
      | some (k, v) =>
        cfg ← applyEntry cfg currentSec k v allowGovernance
      | none =>
        throw s!"invalid TOML line: {line}"
  return cfg

def parseToml (content : String) : Except String Config :=
  parseTomlWithBase content Config.default true

/-- Apply an inline `/// pare` metadata block onto a repository config.
    Governance locks are strictly immutable from inline blocks. -/
def applyInlineBlock (base : Config) (tomlBody : String) : Except String Config :=
  parseTomlWithBase tomlBody base false

/-- Walk upward from `startDir` to VCS root (`.git`) or filesystem root,
    returning the first `pare.toml` or `.pare.toml` found. -/
partial def discoverConfigFile (startDir : System.FilePath) : IO (Option System.FilePath) := do
  let p1 := startDir / "pare.toml"
  if ← p1.pathExists then
    return some p1
  let p2 := startDir / ".pare.toml"
  if ← p2.pathExists then
    return some p2
  let gitDir := startDir / ".git"
  if ← gitDir.pathExists then
    return none
  match startDir.parent with
  | none => return none
  | some parent =>
    if parent == startDir then
      return none
    else
      discoverConfigFile parent

def loadConfig (explicitPath : Option System.FilePath) (startDir : System.FilePath) : IO (Except String Config) := do
  match explicitPath with
  | some p =>
    if !(← p.pathExists) then
      return .error s!"config file not found: {p}"
    let content ← IO.FS.readFile p
    return parseToml content
  | none =>
    match ← discoverConfigFile startDir with
    | some p =>
      let content ← IO.FS.readFile p
      return parseToml content
    | none =>
      return .ok Config.default

end PareLean.Config
