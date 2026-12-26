import math.EventLaunchScale
import math.EventSingleRead
import math.AxiomScan

/-!
# Precision and information in an untimed pair

Inspect the principal results by name and check all imported local declarations.
-/

#print axioms Theory.EventGeometry.Crossing.follows
#print axioms Theory.EventGeometry.Crossing.Forward.limit
#print axioms Theory.EventGeometry.Crossing.schedule
#print axioms Theory.EventGeometry.Crossing.aligned
#print axioms Theory.EventGeometry.Crossing.gain
#print axioms Theory.EventGeometry.Crossing.bias
#print axioms Theory.EventGeometry.Crossing.consistent
#print axioms Theory.EventGeometry.Crossing.matched
#print axioms Theory.EventGeometry.Crossing.quadratic
#print axioms Theory.EventGeometry.Crossing.difference
#print axioms Theory.EventGeometry.Crossing.sharp
#print axioms Theory.EventGeometry.Crossing.Rises.interval
#print axioms Theory.EventGeometry.Crossing.decline
#print axioms Theory.EventGeometry.Crossing.Rises.stop
#print axioms Theory.EventGeometry.Crossing.coincide
#print axioms Theory.EventGeometry.Crossing.displayed
#print axioms Theory.EventGeometry.Crossing.spread_rate
#print axioms Theory.EventGeometry.Crossing.spread_rises
#print axioms Theory.EventGeometry.Crossing.kick_rate
#print axioms Theory.EventGeometry.Crossing.kick_rises
#print axioms Theory.EventGeometry.Crossing.alone_base
#print axioms Theory.EventGeometry.Crossing.alone_shifted

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let axiomsOf ← Theory.axiomScan env
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut proofs : Nat := 0
  let mut seen : NameSet := {}
  for mod in env.header.modules, data in env.header.moduleData do
    let m := mod.module
    if (`physics).isPrefixOf m || (`problems).isPrefixOf m || (`checks).isPrefixOf m then
      throwError "Unexpected import {m}"
    unless (`math).isPrefixOf m do continue
    modules := modules + 1
    for ci in data.constants do
      if seen.contains ci.name then continue
      seen := seen.insert ci.name
      if ci.isAxiom then throwError "Project axiom {ci.name}"
      for a in ← axiomsOf ci.name do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "Unexpected axiom {a} used by {ci.name}"
      declarations := declarations + 1
      if ci.isTheorem then proofs := proofs + 1
  logInfo m!"Checked {declarations} declarations including {proofs} proofs in {modules} math modules."
