import math.EventCrossingNoSpeed
import physics.EventNormalCrossing
import physics.EventSurveyDecision
import math.AxiomScan

/-!
# Inferring motion and stress from paired launches

Inspect the principal results by name and check all imported local declarations.
-/

#print axioms Theory.EventGeometry.Crossing.Motion.Path.timelike
#print axioms Theory.EventGeometry.Crossing.Motion.Path.plane
#print axioms Theory.EventGeometry.Crossing.Motion.Path.orthogonal
#print axioms Theory.EventGeometry.Crossing.Motion.Path.wedges
#print axioms Theory.EventGeometry.Crossing.Motion.rest
#print axioms Theory.EventGeometry.Crossing.Motion.different
#print axioms Theory.EventGeometry.Crossing.Motion.form
#print axioms Theory.EventGeometry.Crossing.Motion.Path.path_law
#print axioms Theory.EventGeometry.Crossing.Motion.Path.observations
#print axioms Theory.EventGeometry.Crossing.Motion.Path.radial_law
#print axioms Theory.EventGeometry.Crossing.Motion.Data.supply
#print axioms Theory.EventGeometry.Crossing.Motion.Data.Fits.values
#print axioms Theory.EventGeometry.Crossing.Motion.Data.Fits.check
#print axioms Theory.EventGeometry.Crossing.Motion.Data.Fits.gaps
#print axioms Theory.EventGeometry.Crossing.Motion.Data.Fits.angle
#print axioms Theory.EventGeometry.Crossing.Motion.Data.Fits.gamma
#print axioms Theory.EventGeometry.Crossing.Motion.Data.Fits.velocity
#print axioms Theory.EventGeometry.Crossing.Motion.Data.Fits.moving
#print axioms Theory.EventGeometry.Crossing.Motion.Data.Fits.radial
#print axioms Theory.EventGeometry.Crossing.Motion.Data.Fits.angular
#print axioms Theory.EventGeometry.Crossing.Motion.Data.Fits.criterion
#print axioms Theory.EventGeometry.Crossing.Motion.Data.Fits.recovery
#print axioms Theory.EventGeometry.Crossing.Motion.Data.Fits.halo
#print axioms Theory.EventGeometry.Crossing.Motion.possible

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
