import math.All
import physics.All

/-!
# Audit

Run with `lake env lean checks/Audit.lean` after `lake build`.

It walks over every theorem of the project and lists the logical axioms each one depends on.
A clean run reports only the three standard axioms of Lean and Mathlib: `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` anywhere would show up here as `sorryAx`.

The scan covers every imported project module, including private declarations,
generated helpers and declarations written outside the usual namespace.
Unexpected logical axioms make the command fail.

With LEAN_AXIOM_INDEX=1, also emit the exact set for each declaration.
The indexer joins on Lean's full name, including private prefixes.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let axiomsOf ← Theory.axiomScan env
  let mut thms : Array Name := #[]
  let mut declared : Array Name := #[]
  let mut seen : NameSet := {}
  let mut modules : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`math).isPrefixOf mod.module || (`physics).isPrefixOf mod.module do continue
    if mod.module != `math.All && mod.module != `physics.All then modules := modules + 1
    for n in data.constNames, ci in data.constants do
      if seen.contains n then continue
      seen := seen.insert n
      match ci with
      | .thmInfo _ => thms := thms.push n
      | .axiomInfo _ => declared := declared.push n
      | _ => pure ()
  if modules == 0 || thms.isEmpty then throwError "No installed proofs found"
  logInfo m!"project modules checked (excluding the import file): {modules}"
  let mut used : Array Name := #[]
  let mut bad : Array (Name × Name) := #[]
  let mut written : Nat := 0
  let emitIndex := (← IO.getEnv "LEAN_AXIOM_INDEX") == some "1"
  for n in thms do
    -- a theorem that was typed into a file has a place in a file; the fields of a
    -- structure also have one, and they are assumptions, so they are not counted
    if (← findDeclarationRanges? n).isSome && (env.getProjectionFnInfo? n).isNone then
      written := written + 1
    let axs ← axiomsOf n
    if emitIndex then
      IO.println ("AXIOMS " ++ (toJson (n.toString, axs.map toString)).compress)
    for a in axs do
      unless used.contains a do
        used := used.push a
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        bad := bad.push (n, a)
  logInfo m!"theorem declarations with source locations, excluding projections: {written}"
  logInfo m!"theorems checked, with the ones Lean generates: {thms.size}"
  logInfo m!"axioms declared inside the project: {declared}"
  logInfo m!"axioms used by any theorem: {used}"
  logInfo m!"theorems using anything beyond propext, Classical.choice, Quot.sound: {bad}"
  unless declared.isEmpty && bad.isEmpty do
    throwError "Unexpected logical axioms in the installed library"
