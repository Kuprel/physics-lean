import math.All
import physics.All

/-!
# Proof dependencies for the map

Read the proof terms Lean checked, including private and generated helper
declarations. The Python indexer maps these names back to their source files.
A theorem mentioned only in a comment cannot give a proof edge.
-/

open Lean Elab Command Meta

run_cmd do
  let env ← getEnv
  -- Printing every generated type is expensive. Only the entries in the
  -- map registry need signatures. The dependency export still covers
  -- every declaration, including private and generated ones.
  let registry ← IO.FS.lines ((← IO.getEnv "MAP_RESULTS").getD "results.tsv")
  let mut selected : Std.HashSet String := {}
  let mut targets : Std.HashSet String := {}
  for row in registry do
    if let tag :: decl :: file :: _ := row.splitOn "\t" then
      if ["A", "C", "M", "P", "U"].any (fun p => tag.startsWith p) then
        selected := selected.insert decl
      if tag.startsWith "U" &&
          (file == "math/UnsolvedTargets.lean" || file == "physics/UnsolvedTargets.lean") then
        targets := targets.insert decl
  let output ← match ← IO.getEnv "MAP_OUTPUT" with
    | none => pure none
    | some path => some <$> IO.FS.Handle.mk path .write
  -- Membership follows the import graph. Namespaces are independent of
  -- modules, and a private helper may belong to any namespace.
  -- Generated congruence rules can occur in more than one compiled module.
  -- Keep a project occurrence, as Audit does. A global module lookup
  -- can return a Mathlib occurrence of the same name instead.
  let mut project : NameMap (Name × ConstantInfo) := {}
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`math).isPrefixOf mod.module || (`physics).isPrefixOf mod.module do continue
    for n in data.constNames, ci in data.constants do
      unless project.contains n do project := project.insert n (mod.module, ci)
  let ours := fun n => project.contains n
  for (name, mod, info) in project do
    if info.isAxiom then throwError "Unexpected project axiom {name}"
    let body := (info.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
    if body.contains ``sorryAx || info.type.getUsedConstants.contains ``sorryAx then
      throwError "Incomplete declaration {name} in {mod}"
    -- An inductive type includes the premises of all its constructors.
    -- Keep this structural relation separate from proof-body references.
    let ctors := match info with
      | .inductInfo i => (i.ctors.filter ours).toArray
      | _ => #[]
    let deps := (body.filter ours).map toString
    -- The constants in the hypotheses of the statement: the types of its leading binders,
    -- without unfolding definitions. A conclusion `¬ p` counts `p` as a hypothesis.
    let hyps ← liftTermElabM do
      forallTelescope info.type fun xs concl => do
        -- An open U must be a defined predicate, possibly with parameters.
        -- Check its type separately from the proof audit for solved entries.
        if targets.contains name.toString then
          unless info.isDefinition && !info.isTheorem && concl == mkSort .zero do
            throwError "Open target {name} must be a definition returning Prop"
        let mut acc : Array Name := #[]
        for x in xs do
          acc := acc ++ (← inferType x).getUsedConstants
        if concl.isAppOfArity ``Not 1 then
          acc := acc ++ concl.appArg!.getUsedConstants
        return acc
    let hyps := (hyps.filter ours).map toString
    let stmt := (info.type.getUsedConstants.filter ours).map toString
    let ranges ← findDeclarationRanges? name
    -- Source excerpts omit section variables. Keep the type Lean elaborated,
    -- including implicit parameters, instances and local hypotheses.
    let signature ← liftTermElabM do
      if ranges.isNone || !selected.contains name.toString then return ""
      return (← ppExpr info.type).pretty 100
    let line := ranges.map (·.selectionRange.pos.line)
    let lastLine := ranges.map (·.range.endPos.line)
    let row := Json.mkObj [
      ("id", toJson (toString name)), ("name", toJson (toString (privateToUserName name))),
      ("module", toJson (toString mod)), ("line", toJson line), ("lastLine", toJson lastLine),
      ("theorem", toJson info.isTheorem), ("uses", toJson deps), ("hyps", toJson hyps),
      ("constructors", toJson (ctors.map toString)), ("stmt", toJson stmt), ("signature", toJson signature)]
    match output with
    | some handle => handle.putStrLn row.compress
    | none => IO.println ("MAP " ++ row.compress)
