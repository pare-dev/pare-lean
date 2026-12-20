import Std.Data.HashSet
import PareLean.Report
import PareLean.StrUtil

namespace PareLean.Baseline

open PareLean.StrUtil

structure Entry where
  ruleId : String
  file : String
  fingerprint : String
  deriving Repr, BEq, Hashable

structure Baseline where
  schemaVersion : String := "0.1"
  entries : List Entry := []
  deriving Repr, BEq

def fromDiagnostics (diags : List Report.Diagnostic) : Baseline :=
  let entries := diags.map fun d =>
    { ruleId := d.ruleId, file := d.file, fingerprint := d.fingerprint }
  { entries := entries }

def Entry.toJson (e : Entry) : String :=
  "{" ++
  "\"rule_id\":" ++ Report.jsonEscape e.ruleId ++ "," ++
  "\"file\":" ++ Report.jsonEscape e.file ++ "," ++
  "\"fingerprint\":" ++ Report.jsonEscape e.fingerprint ++
  "}"

def Baseline.toJson (b : Baseline) : String :=
  let entriesJson := String.intercalate "," (b.entries.map Entry.toJson)
  "{" ++
  "\"schema_version\":" ++ Report.jsonEscape b.schemaVersion ++ "," ++
  "\"entries\":[" ++ entriesJson ++ "]" ++
  "}"

private def extractJsonStringField (obj key : String) : Option String := do
  let needle := "\"" ++ key ++ "\":\""
  match obj.splitOn needle with
  | _ :: rest :: _ =>
    -- Read until unescaped `"`
    let mut out := ""
    let mut escaped := false
    for c in rest.toList do
      if escaped then
        out := out.push c
        escaped := false
      else if c == '\\' then
        escaped := true
      else if c == '"' then
        return out
      else
        out := out.push c
    none
  | _ => none

/-- Parse `.pare-baseline.json` produced by `Baseline.toJson`. -/
def fromJson (content : String) : Except String Baseline := do
  let trimmed := trimStr content
  if !trimmed.startsWith "{" || !trimmed.endsWith "}" then
    throw "invalid baseline JSON: expected object"
  match trimmed.splitOn "\"entries\":[" with
  | [_, rest] =>
    let body := match rest.splitOn "]" with
      | inner :: _ => trimStr inner
      | [] => ""
    if body.isEmpty then
      return { entries := [] }
    let rawObjs := body.splitOn "},{"
    let mut entries : Array Entry := #[]
    for raw in rawObjs do
      let ruleId ← match extractJsonStringField raw "rule_id" with
        | some v => pure v
        | none => throw "invalid baseline entry: missing rule_id"
      let file ← match extractJsonStringField raw "file" with
        | some v => pure v
        | none => throw "invalid baseline entry: missing file"
      let fp ← match extractJsonStringField raw "fingerprint" with
        | some v => pure v
        | none => throw "invalid baseline entry: missing fingerprint"
      entries := entries.push { ruleId := ruleId, file := file, fingerprint := fp }
    return { entries := entries.toList }
  | _ => throw "invalid baseline JSON: missing entries array"

/-- Filter out diagnostics that match an entry in the baseline by `(ruleId, file, fingerprint)`. -/
def filterDiagnostics (b : Baseline) (diags : List Report.Diagnostic) : List Report.Diagnostic := Id.run do
  let mut seen : Std.HashSet String := {}
  for e in b.entries do
    seen := seen.insert (e.ruleId ++ "\x00" ++ e.file ++ "\x00" ++ e.fingerprint)
  return diags.filter fun d =>
    !(seen.contains (d.ruleId ++ "\x00" ++ d.file ++ "\x00" ++ d.fingerprint))

def loadFile (path : System.FilePath) : IO (Except String Baseline) := do
  if !(← path.pathExists) then
    return .error s!"baseline file not found: {path}"
  let content ← IO.FS.readFile path
  return fromJson content

def writeFile (path : System.FilePath) (b : Baseline) : IO Unit :=
  IO.FS.writeFile path (b.toJson ++ "\n")

end PareLean.Baseline
