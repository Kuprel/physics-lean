import FromAxioms

/-!
# Proof dependencies for the map

Read the proof terms Lean checked, including private and generated helper
declarations. The Python indexer maps these names back to their source files.
A theorem mentioned only in a comment cannot give a proof edge.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let ours (n : Name) := (`FromAxioms).isPrefixOf (privateToUserName n)
  for (name, info) in env.constants do
    unless ours name do continue
    let some mod ← findModuleOf? name | continue
    let body := (info.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
    let deps := (body.filter ours).map toString
    let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
    let row := Json.mkObj [
      ("id", toJson (toString name)), ("name", toJson (toString (privateToUserName name))),
      ("module", toJson (toString mod)), ("line", toJson line),
      ("theorem", toJson info.isTheorem), ("uses", toJson deps)]
    IO.println ("MAP " ++ row.compress)
