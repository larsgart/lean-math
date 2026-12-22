import Lean
/-! Axiom audit: `lake env lean --run scripts/Audit.lean NAMES_OUT Module...`
Fails if any declaration in the given modules depends on an axiom outside the standard three.
This catches `sorry` (`sorryAx`), custom `axiom`s, and `native_decide`.
Also writes the public declaration names to NAMES_OUT, for the deep check in `verify`. -/
open Lean

def standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let names :: mods := args | throw <| IO.userError "usage: Audit.lean NAMES_OUT MODULE..."
  let mods := mods.toArray.map String.toName
  let out ← IO.FS.Handle.mk names .write
  let env ← importModules (mods.map ({ module := · })) {}
  let mut bad := 0
  let mut total := 0
  for mod in mods do
    let some idx := env.getModuleIdx? mod | throw <| IO.userError s!"module {mod} not found"
    for c in env.header.moduleData[idx.toNat]!.constNames do
      total := total + 1
      unless c.isInternal || isPrivateName c do out.putStrLn (toString c)
      let (axs, _) ← (collectAxioms c : CoreM _).toIO
        { fileName := "<audit>", fileMap := default } { env }
      let extra := axs.filter (!standard.contains ·)
      if !extra.isEmpty && !c.isInternal then
        IO.println s!"  {mod}: {c} depends on {extra.toList}"
      if !extra.isEmpty then bad := bad + 1
  if bad == 0 then
    IO.println s!"  {total} declarations, standard axioms only"
    return 0
  return 1
