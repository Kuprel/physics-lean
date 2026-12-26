import math.EventGateExample
import math.EventAxisArea
import math.EventAxisOmission
import physics.EventFlashForecast
import physics.EventFlashTest
import math.AxiomScan

/-!
# One-axis measurements, finite predictions and exterior reconstruction

Check the main statements by name. Scan every imported project
constant, including helpers and dependencies, for extra axioms.
-/

#print axioms Theory.EventGeometry.Spherical.Normal.recover_gate
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.counter_read
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.phase_window
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.early_read
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.four_ratios
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.finite_test
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.robust_trigger
#print axioms Theory.EventGeometry.Spherical.Radial.test_realized
#print axioms Theory.EventGeometry.Spherical.Optics.Receiver.shift_limit
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.delay_limit
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Recorded.difference
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sweep.measured
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.action_eq
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.intercept_limit
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Recorded.deficit_limit
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Recorded.under
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Recorded.separate
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Survey.reconstruction
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Survey.unique
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Survey.tensor
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Survey.energy
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Survey.forecast
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.available
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Survey.withheld
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.omitted
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Survey.ceiling_area
#print axioms Theory.EventGeometry.Spherical.Radial.Shell.axis_sharp
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.budget_upper
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Recorded.joint
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Recorded.complete
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Recorded.four_window
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Recorded.pair_test
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Recorded.estimate
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.Recorded.stopping
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.prediction
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.realized
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.quick_prediction
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.fast_realized
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.repeatable
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.protected_test
#print axioms Theory.EventGeometry.Spherical.Radial.AxisSurvey.halo_safe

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
