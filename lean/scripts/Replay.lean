import Lean.Replay

/-!
Kernel replay. Usage (from the package directory, after building the module):

    lake env lean --run scripts/Replay.lean MODULE

Sends every declaration of exactly this module to the kernel again, on top of its imports. This
detects declarations added without a kernel check. It follows `leanchecker`, which also selects
all modules with the given prefix and can crash when it replays a module together with its imports.
-/

open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let [arg] := args | throw <| IO.userError "usage: Replay.lean MODULE"
  let module := arg.toName
  initSearchPath (← findSysroot)
  let file ← findOLean module
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then files := files.push part
  let parts ← readModuleDataParts files
  let some (first, _) := parts[0]? | throw <| IO.userError s!"no data for {module}"
  let some (last, _) := parts.back? | throw <| IO.userError s!"no data for {module}"
  let (_, state) ← (importModulesCore first.imports).run
  let env ← finalizeImport state first.imports {} 0 false false (isModule := true)
  -- The last part is the most private one and contains the constants of the others.
  let mut constants := {}
  for name in last.constNames, info in last.constants do
    constants := constants.insert name info
  try discard <| env.toKernelEnv.replay constants
  catch e =>
    IO.eprintln s!"Kernel replay of {module} failed: {e}"
    return 1
  IO.println s!"Kernel replay passed: {module}, {last.constNames.size} constants"
  return 0
