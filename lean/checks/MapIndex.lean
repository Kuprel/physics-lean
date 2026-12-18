import math.All
import physics.All

/-!
# Proof dependencies for the map

Read the proof terms Lean checked, including private and generated helper
declarations. The Python indexer maps these names back to their source files.
A theorem mentioned only in a comment cannot give a proof edge.
-/

open Lean Elab Command Meta

/-- Predicates asserted directly by a theorem, including on a constructed
witness. Do not count a predicate under negation, disjunction or implication. -/
private partial def resultPredicates (e : Expr) : Array Name := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    return resultPredicates e.appFn!.appArg! ++ resultPredicates e.appArg!
  if e.isAppOfArity ``Exists 2 then
    if let .lam _ _ body _ := e.appArg!.consumeMData then
      return resultPredicates body
  if let some n := e.getAppFn.constName? then return #[n]
  return #[]

run_cmd do
  let env ← getEnv
  let ours (n : Name) := (`Theory).isPrefixOf (privateToUserName n)
  for (name, info) in env.constants do
    unless ours name do continue
    let some mod ← findModuleOf? name | continue
    let body := (info.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
    let deps := (body.filter ours).map toString
    -- The constants in the hypotheses of the statement: the types of its leading binders,
    -- without unfolding definitions. A conclusion `¬ p` counts `p` as a hypothesis.
    let (hyps, results) ← liftTermElabM do
      forallTelescope info.type fun xs concl => do
        let mut acc : Array Name := #[]
        for x in xs do
          acc := acc ++ (← inferType x).getUsedConstants
        if concl.isAppOfArity ``Not 1 then
          acc := acc ++ concl.appArg!.getUsedConstants
        return (acc, resultPredicates concl)
    let hyps := (hyps.filter ours).map toString
    let stmt := (info.type.getUsedConstants.filter ours).map toString
    let ranges ← findDeclarationRanges? name
    -- Source excerpts omit section variables. Keep the type Lean elaborated,
    -- including implicit parameters, instances and local hypotheses.
    let signature ← liftTermElabM do
      if ranges.isNone then return ""
      return (← ppExpr info.type).pretty 100
    let line := ranges.map (·.selectionRange.pos.line)
    let lastLine := ranges.map (·.range.endPos.line)
    let row := Json.mkObj [
      ("id", toJson (toString name)), ("name", toJson (toString (privateToUserName name))),
      ("module", toJson (toString mod)), ("line", toJson line), ("lastLine", toJson lastLine),
      ("theorem", toJson info.isTheorem), ("uses", toJson deps), ("hyps", toJson hyps),
      ("results", toJson ((results.filter ours).map toString)),
      ("stmt", toJson stmt), ("signature", toJson signature)]
    IO.println ("MAP " ++ row.compress)
