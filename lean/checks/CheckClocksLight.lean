import math.EventShadowFreedom
import math.EventShadowAxis
import math.EventPairTolerance
import math.AxiomScan

/-!
# Verify the axioms used by clocks and light and its mathematical dependencies
-/

#print axioms Theory.JacobiEvolution.Coupled.Full.sample_eq
#print axioms Theory.JacobiEvolution.Coupled.Full.Rotating.constraints
#print axioms Theory.JacobiEvolution.Coupled.Full.Rotating.elapsed
#print axioms Theory.JacobiEvolution.Coupled.Full.recover
#print axioms Theory.JacobiEvolution.Coupled.Full.read_time
#print axioms Theory.JacobiEvolution.Coupled.Full.good_near
#print axioms Theory.EventGeometry.Orbital.Circle.geodesic
#print axioms Theory.EventGeometry.Orbital.Circle.curvature_diagonal
#print axioms Theory.EventGeometry.Orbital.Circle.parallel
#print axioms Theory.EventGeometry.Orbital.Circle.isCurvature
#print axioms Theory.EventGeometry.Orbital.Circle.cap
#print axioms Theory.EventGeometry.Orbital.Circle.rider_radius
#print axioms Theory.EventGeometry.Orbital.Ray.passage_iff
#print axioms Theory.EventGeometry.Orbital.Ray.circular_iff
#print axioms Theory.EventGeometry.Orbital.Lab.clocks_and_light
#print axioms Theory.EventGeometry.Orbital.Lab.at_half
#print axioms Theory.EventGeometry.Orbital.Observed.clock_and_light
#print axioms Theory.EventGeometry.Orbital.Observed.unique
#print axioms Theory.EventGeometry.Orbital.check_iff
#print axioms Theory.EventGeometry.Orbital.forecast_exact
#print axioms Theory.EventGeometry.Orbital.all_transitions
#print axioms Theory.EventGeometry.Orbital.usable
#print axioms Theory.EventGeometry.Orbital.Solver.solve_eq
#print axioms Theory.EventGeometry.Orbital.Solver.elapsed_eq
#print axioms Theory.EventGeometry.Orbital.Solver.prediction
#print axioms Theory.EventGeometry.Orbital.Solver.half
#print axioms Theory.EventGeometry.Orbital.Solver.recovery_window
#print axioms Theory.EventGeometry.Orbital.stability
#print axioms Theory.EventGeometry.Orbital.no_uniform_precision
#print axioms Theory.EventGeometry.Orbital.Circle.two_choices
#print axioms Theory.EventGeometry.Orbital.Circle.opposite
#print axioms Theory.JacobiEvolution.Coupled.Full.full_rank
#print axioms Theory.JacobiEvolution.Coupled.Full.fit_iff
#print axioms Theory.JacobiEvolution.Coupled.Full.pairs_iff
#print axioms Theory.JacobiEvolution.Coupled.Full.robust_pairs
#print axioms Theory.EventGeometry.Orbital.Interior.jets
#print axioms Theory.EventGeometry.Orbital.Interior.size
#print axioms Theory.EventGeometry.Orbital.Interior.alternatives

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
