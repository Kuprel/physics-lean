import physics.EventDensityBoundary
import math.AxiomScan

/-!
# Sharp density range and stable pressure from finite probability data

Inspect the principal results by name and check all imported local declarations.
-/

#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.rangeP
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.rangeB
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.grazing
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.small_fade
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.derivative
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.bound
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.initial
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.third
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.decomposition
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.quadratic
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.off_center
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.shrinks_uniformly
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.converges
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.correct
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.residual
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.stable
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.reaches
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Saturation.segment
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Allowed.isolated
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.sharp
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.full_range
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.realize
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.identified
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.benchmark
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.narrow
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.relation
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.pressure
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.pressure_cont
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.pressure_halo
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span.robust_pressure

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
