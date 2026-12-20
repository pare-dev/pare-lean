import Lean
import PareLean

unsafe def main (args : List String) : IO UInt32 := do
  PareLean.Verifier.setInitHook Lean.enableInitializersExecution
  PareLean.Cli.run args
