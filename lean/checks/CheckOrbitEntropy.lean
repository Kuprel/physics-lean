import math.EventEntropyObservable
import math.EventEntropyCycle
import math.AxiomScan

/-!
# Schwarzschild entropy from clock tables and two-sector transition ratios

Inspect the principal results by name and check all imported local declarations.
-/

#print axioms Theory.EventGeometry.Entropy.Scatter.row
#print axioms Theory.EventGeometry.Entropy.Scatter.col
#print axioms Theory.EventGeometry.Entropy.Scatter.equal_weight
#print axioms Theory.EventGeometry.Entropy.Scatter.balance
#print axioms Theory.EventGeometry.Entropy.Scatter.ratio
#print axioms Theory.EventGeometry.Entropy.Scatter.sizes
#print axioms Theory.EventGeometry.Entropy.log_low
#print axioms Theory.EventGeometry.Entropy.log_factors
#print axioms Theory.EventGeometry.Entropy.stable
#print axioms Theory.EventGeometry.Entropy.below
#print axioms Theory.EventGeometry.Entropy.growth
#print axioms Theory.EventGeometry.Entropy.Ladder.far
#print axioms Theory.EventGeometry.Entropy.Ladder.inc
#print axioms Theory.EventGeometry.Entropy.Ladder.correct
#print axioms Theory.EventGeometry.Entropy.Ladder.scale
#print axioms Theory.EventGeometry.Entropy.Ladder.assemble
#print axioms Theory.EventGeometry.Entropy.States.count_ratio
#print axioms Theory.EventGeometry.Entropy.States.net_eq
#print axioms Theory.EventGeometry.Entropy.States.readable
#print axioms Theory.EventGeometry.Entropy.States.increments
#print axioms Theory.EventGeometry.Entropy.States.local_slope
#print axioms Theory.EventGeometry.Entropy.States.quarter
#print axioms Theory.EventGeometry.Entropy.strength
#print axioms Theory.EventGeometry.Entropy.transmitted
#print axioms Theory.EventGeometry.Entropy.Ladder.spectrum
#print axioms Theory.EventGeometry.Entropy.Ladder.packet
#print axioms Theory.EventGeometry.Entropy.Ladder.from_flux
#print axioms Theory.EventGeometry.Entropy.Scatter.emits
#print axioms Theory.EventGeometry.Entropy.Scatter.absorbs
#print axioms Theory.EventGeometry.Entropy.spectators
#print axioms Theory.EventGeometry.Entropy.rounded.positive
#print axioms Theory.EventGeometry.Entropy.rounded.floor
#print axioms Theory.EventGeometry.Entropy.rounded.bounds
#print axioms Theory.EventGeometry.Entropy.rounded.agrees
#print axioms Theory.EventGeometry.Entropy.Ladder.positive
#print axioms Theory.EventGeometry.Entropy.Ladder.realizes
#print axioms Theory.EventGeometry.Entropy.Ladder.bounded
#print axioms Theory.EventGeometry.Entropy.example_count
#print axioms Theory.EventGeometry.Entropy.rigidity
#print axioms Theory.EventGeometry.Entropy.Reads.value
#print axioms Theory.EventGeometry.Entropy.pair
#print axioms Theory.EventGeometry.Entropy.empty
#print axioms Theory.EventGeometry.Entropy.available
#print axioms Theory.EventGeometry.Entropy.Accepted.decoded
#print axioms Theory.EventGeometry.Entropy.Accepted.state_count
#print axioms Theory.EventGeometry.Entropy.Accepted.predicted
#print axioms Theory.EventGeometry.Entropy.obtain_tables
#print axioms Theory.EventGeometry.Entropy.realized
#print axioms Theory.EventGeometry.Entropy.cycle
#print axioms Theory.EventGeometry.Entropy.obstruction
#print axioms Theory.EventGeometry.Entropy.fails
#print axioms Theory.EventGeometry.Entropy.correction
#print axioms Theory.EventGeometry.Entropy.necessary
#print axioms Theory.EventGeometry.Entropy.midpoint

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
