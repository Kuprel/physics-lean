import FromAxioms

/-!
# Audit

Run with `lake env lean Audit.lean` after `lake build`.

It walks over every theorem of the project and lists the logical axioms each one depends on.
A clean run reports only the three standard axioms of Lean and Mathlib: `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` anywhere would show up here as `sorryAx`.

It prints two counts. The first is the number of theorems and lemmas written out in the
files. The second also counts the helper theorems that Lean generates by itself.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  -- a theorem belongs to the project if its name starts with `FromAxioms`, private or not
  let ours (n : Name) : Bool := (`FromAxioms).isPrefixOf (privateToUserName n)
  let thms := env.constants.fold (init := (#[] : Array Name)) fun acc n ci =>
    if ours n then
      match ci with
      | .thmInfo _ => acc.push n
      | _ => acc
    else acc
  let declared := env.constants.fold (init := (#[] : Array Name)) fun acc n ci =>
    if ours n then
      match ci with
      | .axiomInfo _ => acc.push n
      | _ => acc
    else acc
  let mut used : Array Name := #[]
  let mut bad : Array (Name × Name) := #[]
  let mut written : Nat := 0
  for n in thms do
    -- a theorem that was typed into a file has a place in a file; the fields of a
    -- structure also have one, and they are assumptions, so they are not counted
    if (← findDeclarationRanges? n).isSome && (env.getProjectionFnInfo? n).isNone then
      written := written + 1
    let axs ← collectAxioms n
    for a in axs do
      unless used.contains a do
        used := used.push a
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        bad := bad.push (n, a)
  logInfo m!"theorems and lemmas written in the files: {written}"
  logInfo m!"theorems checked, with the ones Lean generates: {thms.size}"
  logInfo m!"axioms declared inside the project: {declared}"
  logInfo m!"axioms used by any theorem: {used}"
  logInfo m!"theorems using anything beyond propext, Classical.choice, Quot.sound: {bad}"
