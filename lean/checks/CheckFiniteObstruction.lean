import math.EventFiniteObstruction
import physics.EventSurveyDecision
import math.AxiomScan

/-!
# What no finite set of normal clock readings determines in the halo model

Inspect the principal results by name and check all imported local declarations.
-/

#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.correction
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.control
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Kernel.fades
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.vanish
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.peak_deriv
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.shrinks
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.raise
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.tilt
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.weight
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.equal_integrals
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.same_duration
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.same_bend
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.deriv_ramp
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.step_fades
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.step_bounds
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.one_sided
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.spike
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.adjust
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.joint
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.room
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.margin
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.declining
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.finiteness
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.small
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.energy
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.isolated
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.close
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Shot.exact_images
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.all_images
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.unchanged_sites
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.gate
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.between
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Through.gap
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.Through.long
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.original
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.central
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.family
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.interval
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.unrestricted
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.density
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.remember
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.retain
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.capture
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.nearby
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.no_floor
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.unbounded
#print axioms Theory.EventGeometry.Spherical.Radial.Perturb.separation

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
