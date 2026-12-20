import PareLean

open PareLean.Config
open PareLean.Cli

private def runInTempDir (tag : String) (f : System.FilePath → IO α) : IO α := do
  let root := (← PareLean.Discovery.tempBaseDir "tmp-scale") / s!"{tag}-{← IO.monoNanosNow}"
  IO.FS.createDirAll root
  try f root
  finally
    if ← root.pathExists then
      IO.FS.removeDirAll root

private def synthesizeLayeredAcyclicRepo (root : System.FilePath) (numModules : Nat) : IO Nat := do
  let layers := #["L0", "L1", "L2", "L3"]
  for l in layers do
    IO.FS.createDirAll (root / l)
  let perLayer := numModules / layers.size
  let mut expectedEdges : Nat := 0
  for i in [0:numModules] do
    let layerIdx := min (i / max perLayer 1) (layers.size - 1)
    let layerName := layers[layerIdx]!
    let mut lines : Array String := #[]
    if i > 0 then
      let prevIdx := i - 1
      let prevLayer := layers[min (prevIdx / max perLayer 1) (layers.size - 1)]!
      lines := lines.push s!"import {prevLayer}.Mod{prevIdx}"
      expectedEdges := expectedEdges + 1
    if i >= 4 then
      let lowerIdx := i / 2
      let lowerLayer := layers[min (lowerIdx / max perLayer 1) (layers.size - 1)]!
      lines := lines.push s!"import {lowerLayer}.Mod{lowerIdx}"
      expectedEdges := expectedEdges + 1
    lines := lines.push s!"/-- Docstring for Mod{i}: mentions sorry and import Fake.Cycle safely. -/"
    lines := lines.push "/- outer comment /- nested comment with sorry and admit -/ -/"
    lines := lines.push s!"def decoy{i} : String := \"import Fake; sorry; -- pare: file-ignore dag/*\""
    lines := lines.push s!"def compute{i} (x : Nat) : Nat := x + {i}"
    lines := lines.push s!"theorem prop{i} (n : Nat) : n + {i} = n + {i} := rfl"
    IO.FS.writeFile (root / layerName / s!"Mod{i}.lean") (String.intercalate "\n" lines.toList ++ "\n")
  return expectedEdges

private def runScaleBench (numModules : Nat) : IO Nat := do
  runInTempDir s!"pare-lean-scale-{numModules}" fun dir => do
    let expectedEdges ← synthesizeLayeredAcyclicRepo dir numModules
    let cfg : Config := {
      dag := { layers := ["L0", "L1", "L2", "L3"], maxTransitiveImports := 4000 }
      dedup := { minStatements := 8, burstThreshold := 10, ignoreSymbols := ["main"] }
    }
    let t0 ← IO.monoMsNow
    let res1 ← checkTargetWithStats dir cfg
    let json1 ← match res1 with
      | .ok r1 => pure r1.report.toJson
      | .error err => throw <| IO.userError s!"FAIL [scale-{numModules}]: {err}"
    let t1 ← IO.monoMsNow
    let elapsed := t1 - t0

    let res2 ← checkTargetWithStats dir cfg
    match res1, res2 with
    | .ok r1, .ok r2 =>
      if r1.discoveredFiles != numModules then
        throw <| IO.userError s!"FAIL [scale-{numModules}]: expected {numModules} discovered files, got {r1.discoveredFiles}"
      if r1.parsedEdges != expectedEdges then
        throw <| IO.userError s!"FAIL [scale-{numModules}]: expected {expectedEdges} parsed edges, got {r1.parsedEdges}"
      if r1.report.summary.errors != 0 || r1.report.diagnostics.length != 0 then
        throw <| IO.userError s!"FAIL [scale-{numModules}]: expected 0 diagnostics, got {r1.report.diagnostics.length}"
      if json1 != r2.report.toJson then
        throw <| IO.userError s!"FAIL [scale-{numModules}]: non-deterministic JSON output"
      return elapsed
    | _, _ =>
      throw <| IO.userError s!"FAIL [scale-{numModules}]: checkTargetWithStats returned error"

private def runCloneBurstBench (numModules : Nat) : IO (Nat × Nat) := do
  runInTempDir s!"pare-lean-burst-{numModules}" fun dir => do
    let pkg := dir / "Burst"
    IO.FS.createDirAll pkg
    for i in [0:numModules] do
      let body :=
        s!"def dupHelper{i} (a b c : Nat) : Nat :=\n" ++
        "  let x := a + b\n" ++
        "  let y := x * c\n" ++
        "  if y == 0 then a + 1 else y + b\n"
      IO.FS.writeFile (pkg / s!"M{i}.lean") body
    let cfg : Config := {
      dag := { layers := [], maxTransitiveImports := 25 }
      dedup := { minStatements := 8, burstThreshold := 10, ignoreSymbols := ["main"] }
    }
    let t0 ← IO.monoMsNow
    let res1 ← checkTargetWithStats dir cfg
    let json1 ← match res1 with
      | .ok r1 => pure r1.report.toJson
      | .error err => throw <| IO.userError s!"FAIL [burst-{numModules}]: {err}"
    let t1 ← IO.monoMsNow
    let elapsed := t1 - t0

    let res2 ← checkTargetWithStats dir cfg
    match res1, res2 with
    | .ok r1, .ok r2 =>
      if r1.discoveredFiles != numModules then
        throw <| IO.userError s!"FAIL [burst-{numModules}]: expected {numModules} discovered files, got {r1.discoveredFiles}"
      if json1 != r2.report.toJson then
        throw <| IO.userError s!"FAIL [burst-{numModules}]: non-deterministic JSON output"
      let hasBurst := r1.report.diagnostics.any (fun d => d.ruleId == "dedup/exact-ast-clone" && d.severity == .warning)
      if !hasBurst then
        throw <| IO.userError s!"FAIL [burst-{numModules}]: expected burst_threshold circuit-breaker warning"
      if r1.report.diagnostics.length > 20 then
        throw <| IO.userError s!"FAIL [burst-{numModules}]: burst circuit-breaker did not truncate (got {r1.report.diagnostics.length})"
      return (elapsed, r1.report.diagnostics.length)
    | _, _ =>
      throw <| IO.userError s!"FAIL [burst-{numModules}]: checkTargetWithStats returned error"

def main : IO UInt32 := do
  let t300 ← runScaleBench 300
  let t3000 ← runScaleBench 3000
  let denom : Float := if t300 == 0 then 1.0 else t300.toFloat
  let ratio : Float := t3000.toFloat / denom
  IO.println s!"[scale] 300-module realistic DAG (595 edges + BFS + JSON):   {t300} ms"
  IO.println s!"[scale] 3000-module realistic DAG (5995 edges + BFS + JSON): {t3000} ms"
  IO.println s!"[scale] scaling ratio t(3000)/t(300): {ratio}"
  if t3000 > 500 && ratio > 25.0 then
    IO.eprintln s!"FAIL [scale]: quadratic regression detected (ratio {ratio} > 25.0, t3000 = {t3000} ms)"
    return 1

  let (tBurst, diagCnt) ← runCloneBurstBench 200
  IO.println s!"[scale] 200-module clone-burst (burst_threshold=10): {tBurst} ms ({diagCnt} truncated diagnostics)"
  if tBurst > 3000 then
    IO.eprintln s!"FAIL [burst]: 200-module clone-burst exceeded 3000 ms ({tBurst} ms)"
    return 1

  IO.println "All pare-lean M1.5 scaling and clone-burst gates passed."
  return 0
