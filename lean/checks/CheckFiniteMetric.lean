import math.EventFortyEightErrors
import physics.EventFiniteNoise
import math.AxiomScan

/-!
# Both metric functions from finite probability data

Inspect the principal results by name and check all imported local declarations.
-/

#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Errors.cos_error
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Errors.phase_bounds
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Errors.interval
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Errors.valid
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Example.uncertain
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.signed
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.relative
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.recovered
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.Tail.error
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.safe
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.finite
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.converges
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.angle
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.fits
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.sixteen
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.frame_sound
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.energy
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.radial_value
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.derivative
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.estimate
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.squeeze
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.eligible
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.choose
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.sound
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.infer
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.halo_answer
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.halo_witness
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.persists
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.resilient
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.robust
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.halo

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
