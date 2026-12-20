import Lean
import Lean.Util.CollectAxioms

namespace PareLean.Verifier

structure ProbeResult where
  env : Option Lean.Environment
  hasErrors : Bool
  errors : List String := []
  warnings : List String := []
  deriving Inhabited

inductive VerifyResult where
  | accepted
  | rejected (reason : String) (diagnostics : List String := [])
  deriving Repr, BEq

initialize initHookRef : IO.Ref (IO Unit) ← IO.mkRef (pure ())

def setInitHook (hook : IO Unit) : IO Unit :=
  initHookRef.set hook

private def ensureSearchPath : IO Unit := do
  let sp ← Lean.searchPathRef.get
  if sp.isEmpty then
    Lean.initSearchPath (← Lean.findSysroot)
  (← initHookRef.get)

private def collectDeclAxioms (env : Lean.Environment) (declName : Lean.Name) : IO (List Lean.Name) := do
  let ctx : Lean.Core.Context := { fileName := "", fileMap := default }
  let st : Lean.Core.State := { env := env }
  let (axs, _) ← Lean.Core.CoreM.toIO (Lean.collectAxioms declName) ctx st
  return axs.toList

/-- Elaborate a Lean 4 source string in-memory against the real Lean 4 kernel
    with a strict `maxHeartbeats` cap, capturing all errors and warnings structurally
    without writing to stdout/stderr. -/
def elaborateSource (src : String) (fileName : String) (maxHeartbeats : Nat) : IO ProbeResult := do
  ensureSearchPath
  let opts := Lean.Options.empty.set `maxHeartbeats maxHeartbeats
  let inputCtx := Lean.Parser.mkInputContext src fileName
  try
    let (header, parserState, messages) ← Lean.Parser.parseHeader inputCtx
    let (env, messages) ← Lean.Elab.processHeader header opts messages inputCtx
    let env := env.setMainModule `PareProbe
    let commandState := Lean.Elab.Command.mkState env messages opts
    let s ← Lean.Elab.IO.processCommands inputCtx parserState commandState
    let allMsgs ← s.commandState.messages.toList.mapM (fun m => do
      let txt ← m.toString (includeEndPos := false)
      return (m.severity, txt))
    let errs := allMsgs.filterMap (fun (sev, txt) => if sev == .error then some txt else none)
    let warns := allMsgs.filterMap (fun (sev, txt) => if sev == .warning then some txt else none)
    let hasErr := s.commandState.messages.hasErrors
    return {
      env := if hasErr then none else some s.commandState.env
      hasErrors := hasErr
      errors := errs
      warnings := warns
    }
  catch e =>
    return {
      env := none
      hasErrors := true
      errors := [e.toString]
      warnings := []
    }

/-- Gate a proposed single-declaration proof edit through isolated kernel re-elaboration:
    1. Both original and edited sources must elaborate cleanly within `maxHeartbeats`.
    2. Target declaration must exist in both environments.
    3. Universe level parameters must be identical (`levelParams == levelParams`).
    4. Declaration types must be equivalent (`Expr.eqv`).
    5. Axiom footprint must not grow (no newly introduced `sorryAx` or extra axioms). -/
def verifyEdit (origSrc editedSrc fileName declNameStr : String) (maxHeartbeats : Nat) : IO VerifyResult := do
  let declName := declNameStr.toName
  let origProbe ← elaborateSource origSrc fileName maxHeartbeats
  let some origEnv := origProbe.env
    | return .rejected "original source failed elaboration within heartbeat limit" origProbe.errors
  let editedProbe ← elaborateSource editedSrc fileName maxHeartbeats
  let some editedEnv := editedProbe.env
    | return .rejected "edited source failed kernel re-elaboration or exceeded max_probe_heartbeats" editedProbe.errors

  let some origInfo := origEnv.find? declName
    | return .rejected s!"declaration `{declNameStr}` not found in original environment"
  let some editedInfo := editedEnv.find? declName
    | return .rejected s!"declaration `{declNameStr}` not found in edited environment"

  if origInfo.levelParams != editedInfo.levelParams then
    return .rejected s!"universe level parameters changed for `{declNameStr}`"

  if !Lean.Expr.eqv origInfo.type editedInfo.type then
    return .rejected s!"declaration type changed (Expr.eqv false) for `{declNameStr}`"

  let origAxioms ← collectDeclAxioms origEnv declName
  let editedAxioms ← collectDeclAxioms editedEnv declName
  for ax in editedAxioms do
    if !origAxioms.contains ax then
      return .rejected s!"edit introduced new axiom `{ax}` in `{declNameStr}`" editedProbe.warnings

  return .accepted

end PareLean.Verifier
