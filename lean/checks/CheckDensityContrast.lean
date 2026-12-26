import physics.EventDensityContrast
import math.AxiomScan

/-!
# Finite shell averages and pointwise density ambiguity in the same experiment

Inspect the principal results by name and check all imported local declarations.
-/

#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.computed
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.answer
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.located
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.pair_cont
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.surround
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.supply
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.available
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.ninety_six
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.share_ok
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.shell_value
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.observe
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.remember_read
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.shell_fixed
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.together
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.exactly
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter.combined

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
