import Lean

namespace PareLean.Verifier

inductive VerifyResult where
  | accepted
  | rejected (reason : String)
  deriving Repr, BEq

private def ensureSearchPath : IO Unit := do
  let sp ← Lean.searchPathRef.get
  if sp.isEmpty then
    Lean.initSearchPath (← Lean.findSysroot)

private def collectDeclAxioms (env : Lean.Environment) (declName : Lean.Name) : List Lean.Name :=
  let (_, st) := (Lean.CollectAxioms.collect declName).run env {}
  st.axioms.toList

/-- Elaborate a Lean 4 source string in-memory against the real Lean 4 kernel
    with a strict `maxHeartbeats` cap. -/
def elaborateSource (src : String) (fileName : String) (maxHeartbeats : Nat) : IO (Option Lean.Environment) := do
  ensureSearchPath
  let opts := Lean.Options.empty.setNat `maxHeartbeats maxHeartbeats
  try
    let (env, ok) ← Lean.Elab.runFrontend src opts fileName `PareProbe
    if ok then
      return some env
    else
      return none
  catch _ =>
    return none

/-- Gate a proposed single-declaration proof edit through isolated kernel re-elaboration:
    1. Both original and edited sources must elaborate cleanly within `maxHeartbeats`.
    2. Target declaration must exist in both environments.
    3. Universe level parameters must be identical (`levelParams == levelParams`).
    4. Declaration types must be equivalent (`Expr.eqv`).
    5. Axiom footprint must not grow (no newly introduced `sorryAx` or extra axioms). -/
def verifyEdit (origSrc editedSrc fileName declNameStr : String) (maxHeartbeats : Nat) : IO VerifyResult := do
  let declName := declNameStr.toName
  let some origEnv ← elaborateSource origSrc fileName maxHeartbeats
    | return .rejected "original source failed elaboration within heartbeat limit"
  let some editedEnv ← elaborateSource editedSrc fileName maxHeartbeats
    | return .rejected "edited source failed kernel re-elaboration or exceeded max_probe_heartbeats"

  let some origInfo := origEnv.find? declName
    | return .rejected s!"declaration `{declNameStr}` not found in original environment"
  let some editedInfo := editedEnv.find? declName
    | return .rejected s!"declaration `{declNameStr}` not found in edited environment"

  if origInfo.levelParams != editedInfo.levelParams then
    return .rejected s!"universe level parameters changed for `{declNameStr}`"

  if !Lean.Expr.eqv origInfo.type editedInfo.type then
    return .rejected s!"declaration type changed (Expr.eqv false) for `{declNameStr}`"

  let origAxioms := collectDeclAxioms origEnv declName
  let editedAxioms := collectDeclAxioms editedEnv declName
  for ax in editedAxioms do
    if !origAxioms.contains ax then
      return .rejected s!"edit introduced new axiom `{ax}` in `{declNameStr}`"

  return .accepted

end PareLean.Verifier
