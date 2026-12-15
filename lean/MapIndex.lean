import FromAxioms

/-!
# Proof dependencies for the map

Read the proof terms Lean checked, including private and generated helper
declarations. The Python indexer maps these names back to their source files.
A theorem mentioned only in a comment cannot give a proof edge.
-/

open Lean Elab Command Meta

run_cmd do
  let env ← getEnv
  let ours (n : Name) := (`FromAxioms).isPrefixOf (privateToUserName n)
  for (name, info) in env.constants do
    unless ours name do continue
    let some mod ← findModuleOf? name | continue
    let body := (info.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
    let deps := (body.filter ours).map toString
    -- The constants in the hypotheses of the statement: the types of its leading binders,
    -- without unfolding definitions. A conclusion `¬ p` counts `p` as a hypothesis.
    let hyps ← liftTermElabM do
      forallTelescope info.type fun xs concl => do
        let mut acc : Array Name := #[]
        for x in xs do
          acc := acc ++ (← inferType x).getUsedConstants
        if concl.isAppOfArity ``Not 1 then
          acc := acc ++ concl.appArg!.getUsedConstants
        return acc
    let hyps := (hyps.filter ours).map toString
    let stmt := (info.type.getUsedConstants.filter ours).map toString
    let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
    let row := Json.mkObj [
      ("id", toJson (toString name)), ("name", toJson (toString (privateToUserName name))),
      ("module", toJson (toString mod)), ("line", toJson line),
      ("theorem", toJson info.isTheorem), ("uses", toJson deps), ("hyps", toJson hyps),
      ("stmt", toJson stmt)]
    IO.println ("MAP " ++ row.compress)
