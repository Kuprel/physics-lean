import physics.EventFiniteHalo
import math.EventTwelveProbabilities
import math.AxiomScan

/-!
# Finite geometry from twelve probability entries

Inspect the principal results by name and check all imported local declarations.
-/

#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.constraint
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.rate
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.compare
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.inner
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.outer
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.interval
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.forecast
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Example.prediction
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Example.realized
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Example.receiver1
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Example.receiver2
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Example.receiver3
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.reduced
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.tight
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.eventually_tight
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.encloses
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.sound
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.sufficient
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.all_models
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.twelve
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.reading_limit
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.stable
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.robust_twelve
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.of_check
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.finite_prediction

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
    -- Modules with fixed numerical values live in physics. No physical premise may enter.
    if #[`physics.Axioms, `physics.ExperimentalConditions].contains m ||
        (`problems).isPrefixOf m || (`checks).isPrefixOf m then
      throwError "Unexpected import {m}"
    unless (`math).isPrefixOf m || (`physics).isPrefixOf m do continue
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
  logInfo m!"Checked {declarations} declarations including {proofs} proofs in {modules} project modules."
