import PareLean.Sha256

namespace PareLean.Report

inductive Severity where
  | error
  | warning
  | note
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Strength where
  | hard
  | strong
  | weak
  deriving Repr, BEq, DecidableEq, Inhabited

def Severity.toString : Severity → String
  | .error => "error"
  | .warning => "warning"
  | .note => "note"

def Severity.toTextLabel : Severity → String
  | .error => "error"
  | .warning => "warn"
  | .note => "note"

def Strength.toString : Strength → String
  | .hard => "hard"
  | .strong => "strong"
  | .weak => "weak"

structure Diagnostic where
  ruleId : String
  severity : Severity
  strength : Strength
  suppressed : Bool := false
  suppressionReason : Option String := none
  file : String
  line : Nat
  col : Nat
  endLine : Option Nat := none
  endCol : Option Nat := none
  message : String
  fingerprint : String
  hint : Option String := none
  deriving Repr, BEq, Inhabited

structure Summary where
  errors : Nat := 0
  strongWarnings : Nat := 0
  weakWarnings : Nat := 0
  suppressedUnreasoned : Nat := 0
  suppressedReasoned : Nat := 0
  deriving Repr, BEq

structure Report where
  schemaVersion : String := "0.1"
  tool : String := "pare-lean"
  toolVersion : String
  specRef : String
  summary : Summary
  diagnostics : List Diagnostic
  deriving Repr, BEq

def computeSummary (diags : List Diagnostic) : Summary :=
  diags.foldl (fun acc d =>
    let acc := match d.severity, d.strength with
      | .error, _ => { acc with errors := acc.errors + 1 }
      | .warning, .strong => { acc with strongWarnings := acc.strongWarnings + 1 }
      | .warning, _ => { acc with strongWarnings := acc.strongWarnings + 1 }
      | .note, _ => { acc with weakWarnings := acc.weakWarnings + 1 }
    if d.suppressed then
      match d.suppressionReason with
      | some _ => { acc with suppressedReasoned := acc.suppressedReasoned + 1 }
      | none => { acc with suppressedUnreasoned := acc.suppressedUnreasoned + 1 }
    else
      acc
  ) {}

private def diagLt (a b : Diagnostic) : Bool :=
  if a.file != b.file then a.file < b.file
  else if a.line != b.line then a.line < b.line
  else if a.col != b.col then a.col < b.col
  else if a.ruleId != b.ruleId then a.ruleId < b.ruleId
  else a.fingerprint < b.fingerprint

def sortDiagnostics (diags : List Diagnostic) : List Diagnostic :=
  (diags.toArray.qsort diagLt).toList

def mkReport (toolVersion specRef : String) (diags : List Diagnostic) : Report :=
  let sorted := sortDiagnostics diags
  { toolVersion := toolVersion
    specRef := specRef
    summary := computeSummary sorted
    diagnostics := sorted }

def exitCode (r : Report) (failOnWarn : Bool) : UInt32 :=
  if r.summary.errors > 0 then 1
  else if failOnWarn && r.summary.strongWarnings > 0 then 1
  else 0

def jsonEscape (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    match c with
    | '"' => out := out ++ "\\\""
    | '\\' => out := out ++ "\\\\"
    | '\n' => out := out ++ "\\n"
    | '\r' => out := out ++ "\\r"
    | '\t' => out := out ++ "\\t"
    | _ =>
      if c.toNat < 0x20 then
        let hi := (c.toNat / 16)
        let lo := (c.toNat % 16)
        let hex (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
        out := out ++ "\\u00" ++ String.ofList [hex hi, hex lo]
      else
        out := out.push c
  out := out.push '"'
  return out

private def optStringJson : Option String → String
  | none => "null"
  | some s => jsonEscape s

private def optNatJson : Option Nat → String
  | none => "null"
  | some n => toString n

def Diagnostic.toJson (d : Diagnostic) : String :=
  "{" ++
  "\"rule_id\":" ++ jsonEscape d.ruleId ++ "," ++
  "\"severity\":" ++ jsonEscape d.severity.toString ++ "," ++
  "\"strength\":" ++ jsonEscape d.strength.toString ++ "," ++
  "\"suppressed\":" ++ (if d.suppressed then "true" else "false") ++ "," ++
  "\"suppression_reason\":" ++ optStringJson d.suppressionReason ++ "," ++
  "\"file\":" ++ jsonEscape d.file ++ "," ++
  "\"line\":" ++ toString d.line ++ "," ++
  "\"col\":" ++ toString d.col ++ "," ++
  "\"end_line\":" ++ optNatJson d.endLine ++ "," ++
  "\"end_col\":" ++ optNatJson d.endCol ++ "," ++
  "\"message\":" ++ jsonEscape d.message ++ "," ++
  "\"fingerprint\":" ++ jsonEscape d.fingerprint ++ "," ++
  "\"hint\":" ++ optStringJson d.hint ++
  "}"

def Summary.toJson (s : Summary) : String :=
  "{" ++
  "\"errors\":" ++ toString s.errors ++ "," ++
  "\"strong_warnings\":" ++ toString s.strongWarnings ++ "," ++
  "\"weak_warnings\":" ++ toString s.weakWarnings ++ "," ++
  "\"suppressed_unreasoned\":" ++ toString s.suppressedUnreasoned ++ "," ++
  "\"suppressed_reasoned\":" ++ toString s.suppressedReasoned ++
  "}"

def Report.toJson (r : Report) : String :=
  let diagsJson := String.intercalate "," (r.diagnostics.map Diagnostic.toJson)
  "{" ++
  "\"schema_version\":" ++ jsonEscape r.schemaVersion ++ "," ++
  "\"tool\":" ++ jsonEscape r.tool ++ "," ++
  "\"tool_version\":" ++ jsonEscape r.toolVersion ++ "," ++
  "\"spec_ref\":" ++ jsonEscape r.specRef ++ "," ++
  "\"summary\":" ++ r.summary.toJson ++ "," ++
  "\"diagnostics\":[" ++ diagsJson ++ "]" ++
  "}"

def Report.toText (r : Report) : String := Id.run do
  let mut lines : Array String := #[]
  for d in r.diagnostics do
    let reasonSuffix := match d.suppressionReason with
      | some rsn => s!" [suppressed: {rsn}]"
      | none => if d.suppressed then " [suppressed: no reason]" else ""
    lines := lines.push s!"{d.file}:{d.line}:{d.col}: {d.severity.toTextLabel} [{d.ruleId}] {d.message}{reasonSuffix}"
    if let some h := d.hint then
      lines := lines.push s!"  hint: {h}"
  lines := lines.push s!"pare-lean: {r.summary.errors} errors, {r.summary.strongWarnings} strong warnings, {r.summary.weakWarnings} weak warnings"
  return String.intercalate "\n" lines.toList

end PareLean.Report
