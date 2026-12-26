import Lean

/-!
Axiom audit. Usage (from the package directory, after building the modules):

    lake env lean --run scripts/Audit.lean [--list] ROOT MODULE...

Imports the given modules and inspects every constant, private and auxiliary ones included, that is
declared in a module of the namespace `ROOT` among them and their transitive imports. Fails if one
of these constants depends on an axiom outside `allowed`; `sorry` and `native_decide` are caught
this way. Dependencies are recomputed from the terms instead of read from cached axiom data.
With `--list`, also prints the axioms of each public theorem.
-/

open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure Visit where
  seen : NameHashSet := {}
  axioms : NameSet := {}

/-- Add the axioms reachable from `start` to the state, skipping constants already seen. -/
def visit (env : Environment) (start : Name) (state : Visit) : Visit := Id.run do
  let mut state := state
  let mut stack := #[start]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if state.seen.contains c then continue
    state := { state with seen := state.seen.insert c }
    let some info := env.find? c | continue
    stack := stack ++ info.type.getUsedConstants
    match info with
    | .axiomInfo _ => state := { state with axioms := state.axioms.insert c }
    | .inductInfo v => stack := stack ++ v.ctors.toArray
    | _ =>
      if let some value := info.value? (allowOpaque := true) then
        stack := stack ++ value.getUsedConstants
  return state

def axiomsOf (env : Environment) (c : Name) : List Name :=
  (visit env c {}).axioms.toList

def main (args : List String) : IO UInt32 := do
  let (flags, args) := args.partition (·.startsWith "--")
  let root :: modules := args.map String.toName
    | throw <| IO.userError "usage: Audit.lean [--list] ROOT MODULE..."
  if modules.isEmpty || flags.any (· != "--list") then
    throw <| IO.userError "usage: Audit.lean [--list] ROOT MODULE..."
  initSearchPath (← findSysroot)
  let env ← importModules (modules.toArray.map ({ module := · })) {}
  let mut names : Array Name := #[]
  let mut audited := 0
  for module in env.header.moduleNames, data in env.header.moduleData do
    if root.isPrefixOf module then
      audited := audited + 1
      names := names ++ data.constNames
  for module in modules do
    unless root.isPrefixOf module do
      throw <| IO.userError s!"{module} is not a module of {root}"
  if flags.contains "--list" then
    for c in names do
      if let some (.thmInfo _) := env.find? c then
        unless c.isInternalDetail || isPrivateName c do
          IO.println s!"{c}: {axiomsOf env c}"
  let found := (names.foldl (fun s c => visit env c s) {}).axioms.toList
  let bad := found.filter (!allowed.contains ·)
  unless bad.isEmpty do
    for c in names do
      let extra := (axiomsOf env c).filter (!allowed.contains ·)
      unless extra.isEmpty do IO.eprintln s!"{c}: unexpected axioms {extra}"
    IO.eprintln s!"Axiom audit failed: {bad}"
    return 1
  IO.println s!"Axiom audit passed: {names.size} constants in {audited} modules, axioms {found}"
  if names.isEmpty then IO.println "Warning: the audited modules declare nothing"
  return 0
