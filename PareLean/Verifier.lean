import Lean
import Lean.Util.CollectAxioms

namespace PareLean.Verifier

structure ProbeResult where
  env : Option Lean.Environment
  hasErrors : Bool
  errors : List String := []
  warnings : List String := []
  deriving Inhabited

structure DeclSummary where
  levelParams : List Lean.Name
  type : Lean.Expr
  axioms : List Lean.Name

inductive VerifyResult where
  | accepted
  | rejected (reason : String) (diagnostics : List String := [])
  deriving Repr, BEq

initialize initHookRef : IO.Ref (IO Unit) ← IO.mkRef (pure ())
initialize baseEnvCacheRef : IO.Ref (Option (List Lean.Name × Lean.Environment)) ← IO.mkRef none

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

private def getOrLoadBaseEnv (header : Lean.TSyntax ``Lean.Parser.Module.header)
    (opts : Lean.Options) (messages : Lean.MessageLog) (inputCtx : Lean.Parser.InputContext)
    : IO (Lean.Environment × Lean.MessageLog) := do
  let imports := (Lean.Elab.headerToImports header).map (·.module) |>.toList
  if let some (cachedImports, cachedEnv) ← baseEnvCacheRef.get then
    if cachedImports == imports then
      return (cachedEnv, messages)
  let (env, msgs) ← Lean.Elab.processHeader header opts messages inputCtx
  let env := env.setMainModule `PareProbe
  if !msgs.hasErrors then
    baseEnvCacheRef.set (some (imports, env))
  return (env, msgs)

/-- Elaborate a Lean 4 source string in-memory against the real Lean 4 kernel
    with a strict `maxHeartbeats` cap, reusing the cached base `Environment`
    and capturing all errors and warnings structurally without writing to stdout/stderr. -/
def elaborateSource (src : String) (fileName : String) (maxHeartbeats : Nat) : IO ProbeResult := do
  ensureSearchPath
  let opts := Lean.Options.empty.set `maxHeartbeats maxHeartbeats
  let inputCtx := Lean.Parser.mkInputContext src fileName
  try
    let (header, parserState, messages) ← Lean.Parser.parseHeader inputCtx
    let (env, messages) ← getOrLoadBaseEnv header opts messages inputCtx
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

private def probeDeclSummary (src fileName declNameStr : String) (maxHeartbeats : Nat)
    : IO (Except (String × List String) (DeclSummary × List String)) := do
  let declName := declNameStr.toName
  let probe ← elaborateSource src fileName maxHeartbeats
  let some env := probe.env
    | return .error ("elaboration failed or exceeded max_probe_heartbeats", probe.errors)
  let some info := env.find? declName
    | return .error (s!"declaration `{declNameStr}` not found in environment", probe.errors)
  let axs ← collectDeclAxioms env declName
  return .ok ({ levelParams := info.levelParams, type := info.type, axioms := axs }, probe.warnings)

/-- Gate a proposed single-declaration proof edit through isolated kernel re-elaboration:
    1. Both original and edited sources must elaborate cleanly within `maxHeartbeats`.
    2. Target declaration must exist in both environments.
    3. Universe level parameters must be identical (`levelParams == levelParams`).
    4. Declaration types must be equivalent (`Expr.eqv`).
    5. Axiom footprint must not grow (no newly introduced `sorryAx` or extra axioms). -/
def verifyEdit (origSrc editedSrc fileName declNameStr : String) (maxHeartbeats : Nat) : IO VerifyResult := do
  let (origSum, _) ← match ← probeDeclSummary origSrc fileName declNameStr maxHeartbeats with
    | .ok res => pure res
    | .error (reason, errs) =>
      return .rejected s!"original source: {reason}" errs
  let (editedSum, editedWarns) ← match ← probeDeclSummary editedSrc fileName declNameStr maxHeartbeats with
    | .ok res => pure res
    | .error (reason, errs) =>
      return .rejected s!"edited source: {reason}" errs

  if origSum.levelParams != editedSum.levelParams then
    return .rejected s!"universe level parameters changed for `{declNameStr}`"

  if !Lean.Expr.eqv origSum.type editedSum.type then
    return .rejected s!"declaration type changed (Expr.eqv false) for `{declNameStr}`"

  for ax in editedSum.axioms do
    if !origSum.axioms.contains ax then
      return .rejected s!"edit introduced new axiom `{ax}` in `{declNameStr}`" editedWarns

  return .accepted

end PareLean.Verifier
