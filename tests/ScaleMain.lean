import PareLean

open PareLean.Config
open PareLean.Cli

private def getTempBaseDir : IO System.FilePath := do
  for var in ["TMPDIR", "TEMP", "TMP"] do
    if let some val ← IO.getEnv var then
      if !val.trim.isEmpty then
        return System.FilePath.mk val
  return System.FilePath.mk ".lake" / "tmp-scale"

private def withTempDir (prefixName : String) (act : System.FilePath → IO α) : IO α := do
  let base ← getTempBaseDir
  let now ← IO.monoNanosNow
  let dir := base / s!"{prefixName}-{now}"
  IO.FS.createDirAll dir
  try
    act dir
  finally
    if ← dir.pathExists then
      IO.FS.removeDirAll dir

private def synthesizeLayeredAcyclicRepo (root : System.FilePath) (numModules : Nat) : IO Unit := do
  let layers := #["L0", "L1", "L2", "L3"]
  for l in layers do
    IO.FS.createDirAll (root / l)
  let perLayer := numModules / layers.size
  for i in [0:numModules] do
    let layerIdx := min (i / max perLayer 1) (layers.size - 1)
    let layerName := layers[layerIdx]!
    let mut lines : Array String := #[]
    if i > 0 then
      let prevIdx := i - 1
      let prevLayer := layers[min (prevIdx / max perLayer 1) (layers.size - 1)]!
      lines := lines.push s!"import {prevLayer}.Mod{prevIdx}"
    if i >= 4 then
      let lowerIdx := i / 2
      let lowerLayer := layers[min (lowerIdx / max perLayer 1) (layers.size - 1)]!
      lines := lines.push s!"import {lowerLayer}.Mod{lowerIdx}"
    lines := lines.push s!"def val{i} : Nat := {i}"
    IO.FS.writeFile (root / layerName / s!"Mod{i}.lean") (String.intercalate "\n" lines.toList ++ "\n")

private def runScaleBench (numModules : Nat) : IO Nat := do
  withTempDir s!"pare-lean-scale-{numModules}" fun dir => do
    synthesizeLayeredAcyclicRepo dir numModules
    let cfg : Config := {
      dag := { layers := ["L0", "L1", "L2", "L3"], maxTransitiveImports := 0 }
    }
    let t0 ← IO.monoMsNow
    let res1 ← checkTarget dir cfg
    let t1 ← IO.monoMsNow
    let elapsed := t1 - t0
    let res2 ← checkTarget dir cfg
    match res1, res2 with
    | .ok r1, .ok r2 =>
      if r1.summary.errors != 0 || r1.diagnostics.length != 0 then
        throw <| IO.userError s!"FAIL [scale-{numModules}]: expected 0 diagnostics, got {r1.diagnostics.length}"
      if r1.toJson != r2.toJson then
        throw <| IO.userError s!"FAIL [scale-{numModules}]: non-deterministic JSON output"
      return elapsed
    | _, _ =>
      throw <| IO.userError s!"FAIL [scale-{numModules}]: checkTarget returned error"

def main : IO UInt32 := do
  let t300 ← runScaleBench 300
  let t3000 ← runScaleBench 3000
  let denom : Float := if t300 == 0 then 1.0 else t300.toFloat
  let ratio : Float := t3000.toFloat / denom
  IO.println s!"[scale] 300-module acyclic DAG:   {t300} ms"
  IO.println s!"[scale] 3000-module acyclic DAG:  {t3000} ms"
  IO.println s!"[scale] scaling ratio t(3000)/t(300): {ratio}"
  if ratio > 25.0 then
    IO.eprintln s!"FAIL [scale]: quadratic regression detected (ratio {ratio} > 25.0)"
    return 1
  IO.println "3,000-module DAG scaling gate passed."
  return 0
