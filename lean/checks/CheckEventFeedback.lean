import physics.EventFeedbackComposition
import physics.EventFeedbackCurvature
import physics.EventFeedbackIdentify
import physics.EventFeedbackInterval
import physics.EventFeedbackPredict
import physics.EventFeedbackSeparate
import physics.EventFeedbackLaunch
import physics.EventFeedbackTolerance
import physics.EventFeedbackVacuum
import physics.EventFeedbackWindow
import physics.EventFeedbackSign
import physics.EventFeedbackLocate
import physics.EventFeedbackRobust
import physics.EventFeedbackSingle
import physics.EventFeedbackSigns
import physics.EventFeedbackRecord
import physics.EventFeedbackMargin
import physics.EventFeedbackLater
import physics.EventFeedbackTurns
import physics.EventFeedbackCount
import math.AxiomScan

/-!
# Quantum clocks that drive the expansion and predict each other's returns

Inspect the principal results by name and check all imported local declarations.
-/

#print axioms Theory.EventGeometry.Feedback.Spin.born
#print axioms Theory.EventGeometry.Feedback.Spin.mean
#print axioms Theory.EventGeometry.Feedback.Schrodinger.unique
#print axioms Theory.EventGeometry.Feedback.Pair.Motion.probabilities
#print axioms Theory.EventGeometry.Feedback.Fluid.unique_pressure
#print axioms Theory.EventGeometry.Feedback.Fluid.conservation
#print axioms Theory.EventGeometry.Feedback.Pair.density
#print axioms Theory.EventGeometry.Feedback.Calibrated.law
#print axioms Theory.EventGeometry.Feedback.World.full
#print axioms Theory.EventGeometry.Feedback.World.every_law
#print axioms Theory.EventGeometry.Feedback.History.Constraint.elapsed
#print axioms Theory.EventGeometry.Feedback.History.Constraint.scale
#print axioms Theory.EventGeometry.Feedback.History.Field.unique
#print axioms Theory.EventGeometry.Feedback.Gauge.field
#print axioms Theory.EventGeometry.Feedback.Pair.iff_field
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.launch
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.curvature
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.focus
#print axioms Theory.EventGeometry.Feedback.Pair.realization
#print axioms Theory.EventGeometry.Feedback.unfringe_fringe
#print axioms Theory.EventGeometry.Feedback.Fluid.rate_time
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.readout
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.predicts
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.calibrates
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.forecasts
#print axioms Theory.EventGeometry.Feedback.sample_predicts
#print axioms Theory.EventGeometry.Feedback.sample_attained
#print axioms Theory.EventGeometry.Feedback.sample_static
#print axioms Theory.EventGeometry.Feedback.sample_branch
#print axioms Theory.EventGeometry.Feedback.probe_predicts
#print axioms Theory.EventGeometry.Feedback.probe_attained
#print axioms Theory.EventGeometry.Feedback.probe_static
#print axioms Theory.EventGeometry.Feedback.Pair.continuousAt_predict
#print axioms Theory.EventGeometry.Feedback.Pair.stable
#print axioms Theory.EventGeometry.Feedback.Pair.stable_known
#print axioms Theory.EventGeometry.Feedback.probe_tolerates
#print axioms Theory.EventGeometry.Feedback.unfringeOn_fringe
#print axioms Theory.EventGeometry.Feedback.readout_cubic
#print axioms Theory.EventGeometry.Feedback.Pair.Motion.event
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.composition
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.reads_fraction
#print axioms Theory.EventGeometry.Feedback.probe_fraction
#print axioms Theory.EventGeometry.Feedback.probe_composition
#print axioms Theory.EventGeometry.Feedback.Represents.law
#print axioms Theory.EventGeometry.Feedback.History.launch_slopes
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.slope_ne
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.constants
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.defect
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.attracts_iff
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.calibrated_iff
#print axioms Theory.EventGeometry.Feedback.probe_launch
#print axioms Theory.EventGeometry.Feedback.chain
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.rate_law
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.drift
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.vacuum
#print axioms Theory.EventGeometry.Feedback.probe_vacuum
#print axioms Theory.EventGeometry.Feedback.einstein_sectional
#print axioms Theory.EventGeometry.Feedback.Pair.Curved.flat
#print axioms Theory.EventGeometry.Feedback.Pair.Curved.rate_law
#print axioms Theory.EventGeometry.Feedback.Pair.Curved.departure
#print axioms Theory.EventGeometry.Feedback.probe_curvature
#print axioms Theory.EventGeometry.Feedback.probe_open
#print axioms Theory.EventGeometry.Feedback.Rising.inv_cont
#print axioms Theory.EventGeometry.Feedback.Rising.inv_deriv
#print axioms Theory.EventGeometry.Feedback.settles_on
#print axioms Theory.EventGeometry.Feedback.sign_gap
#print axioms Theory.EventGeometry.Feedback.History.reach_gap
#print axioms Theory.EventGeometry.Feedback.History.overtakes
#print axioms Theory.EventGeometry.Feedback.History.separate
#print axioms Theory.EventGeometry.Feedback.History.agree
#print axioms Theory.EventGeometry.Feedback.Fluid.crossing
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.speed
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.identify
#print axioms Theory.EventGeometry.Feedback.probe_rises
#print axioms Theory.EventGeometry.Feedback.probe_identifies
#print axioms Theory.EventGeometry.Feedback.gap_roots
#print axioms Theory.EventGeometry.Feedback.gap_sign
#print axioms Theory.EventGeometry.Feedback.gap_pair
#print axioms Theory.EventGeometry.Feedback.History.three_meets
#print axioms Theory.EventGeometry.Feedback.History.two_meets
#print axioms Theory.EventGeometry.Feedback.History.overtakes_two
#print axioms Theory.EventGeometry.Feedback.Pair.Curved.speed
#print axioms Theory.EventGeometry.Feedback.Pair.Curved.three_events
#print axioms Theory.EventGeometry.Feedback.Pair.Curved.two_events
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.two_events
#print axioms Theory.EventGeometry.Feedback.probe_reference
#print axioms Theory.EventGeometry.Feedback.probe_certifies
#print axioms Theory.EventGeometry.Feedback.probe_sixth_order
#print axioms Theory.EventGeometry.Feedback.probe_orders
#print axioms Theory.EventGeometry.Feedback.Pair.Curved.launch
#print axioms Theory.EventGeometry.Feedback.Pair.Curved.launch_rates
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.launch_rates
#print axioms Theory.EventGeometry.Feedback.probe_seventh
#print axioms Theory.EventGeometry.Feedback.probe_reference_cubic
#print axioms Theory.EventGeometry.Feedback.probe_three
#print axioms Theory.EventGeometry.Feedback.probe_launch_rates
#print axioms Theory.EventGeometry.Feedback.probe_eighth
#print axioms Theory.EventGeometry.Feedback.stays
#print axioms Theory.EventGeometry.Feedback.passes
#print axioms Theory.EventGeometry.Feedback.cubes_spread
#print axioms Theory.EventGeometry.Feedback.poly_slope
#print axioms Theory.EventGeometry.Feedback.Mesh.holds
#print axioms Theory.EventGeometry.Feedback.Flat.compare
#print axioms Theory.EventGeometry.Feedback.Flat.lower
#print axioms Theory.EventGeometry.Feedback.Flat.upper
#print axioms Theory.EventGeometry.Feedback.Flat.track
#print axioms Theory.EventGeometry.Feedback.posRoof_holds
#print axioms Theory.EventGeometry.Feedback.negFloor_holds
#print axioms Theory.EventGeometry.Feedback.Flat.above
#print axioms Theory.EventGeometry.Feedback.Flat.below
#print axioms Theory.EventGeometry.Feedback.probe_light_units
#print axioms Theory.EventGeometry.Feedback.probe_interval
#print axioms Theory.EventGeometry.Feedback.probe_ratio
#print axioms Theory.EventGeometry.Feedback.Flat.track_to
#print axioms Theory.EventGeometry.Feedback.Flat.rate_above
#print axioms Theory.EventGeometry.Feedback.Flat.rate_below
#print axioms Theory.EventGeometry.Feedback.posRoofLate_holds
#print axioms Theory.EventGeometry.Feedback.negFloorLate_mono
#print axioms Theory.EventGeometry.Feedback.Flat.above_late
#print axioms Theory.EventGeometry.Feedback.Flat.below_late
#print axioms Theory.EventGeometry.Feedback.probe_window
#print axioms Theory.EventGeometry.Feedback.probe_detects
#print axioms Theory.EventGeometry.Feedback.stays_two
#print axioms Theory.EventGeometry.Feedback.Mesh.holds_on
#print axioms Theory.EventGeometry.Feedback.Bent.compare
#print axioms Theory.EventGeometry.Feedback.Bent.launch_rate
#print axioms Theory.EventGeometry.Feedback.Bent.between
#print axioms Theory.EventGeometry.Feedback.Bent.cubes_lower
#print axioms Theory.EventGeometry.Feedback.Bent.cubes_upper
#print axioms Theory.EventGeometry.Feedback.Bent.track_at
#print axioms Theory.EventGeometry.Feedback.Bent.crude
#print axioms Theory.EventGeometry.Feedback.Bent.boot
#print axioms Theory.EventGeometry.Feedback.rate_upper
#print axioms Theory.EventGeometry.Feedback.rate_lower
#print axioms Theory.EventGeometry.Feedback.floor_push
#print axioms Theory.EventGeometry.Feedback.roof_push
#print axioms Theory.EventGeometry.Feedback.start_up
#print axioms Theory.EventGeometry.Feedback.start_down
#print axioms Theory.EventGeometry.Feedback.gap_lower
#print axioms Theory.EventGeometry.Feedback.gap_upper
#print axioms Theory.EventGeometry.Feedback.probe_bent_units
#print axioms Theory.EventGeometry.Feedback.Bent.posClosed_rates
#print axioms Theory.EventGeometry.Feedback.Bent.posClosed
#print axioms Theory.EventGeometry.Feedback.Bent.negClosed_rates
#print axioms Theory.EventGeometry.Feedback.Bent.negClosed
#print axioms Theory.EventGeometry.Feedback.Bent.posOpen_rates
#print axioms Theory.EventGeometry.Feedback.Bent.posOpen
#print axioms Theory.EventGeometry.Feedback.Bent.negOpen_rates
#print axioms Theory.EventGeometry.Feedback.Bent.negOpen
#print axioms Theory.EventGeometry.Feedback.ratio_closed
#print axioms Theory.EventGeometry.Feedback.ratio_open
#print axioms Theory.EventGeometry.Feedback.probe_region
#print axioms Theory.EventGeometry.Feedback.probe_sign
#print axioms Theory.EventGeometry.Feedback.probe_constants
#print axioms Theory.EventGeometry.Feedback.coupling_between
#print axioms Theory.EventGeometry.Feedback.probe_coupling
#print axioms Theory.EventGeometry.Feedback.probe_band
#print axioms Theory.EventGeometry.Feedback.probe_robust
#print axioms Theory.EventGeometry.Feedback.inside_window
#print axioms Theory.EventGeometry.Feedback.probe_calibrated_gap
#print axioms Theory.EventGeometry.Feedback.probe_curvature_window
#print axioms Theory.EventGeometry.Feedback.probe_detects_vacuum
#print axioms Theory.EventGeometry.Feedback.probe_which
#print axioms Theory.EventGeometry.Feedback.probe_both
#print axioms Theory.EventGeometry.Feedback.ratio_sign
#print axioms Theory.EventGeometry.Feedback.probe_vacuum_sign
#print axioms Theory.EventGeometry.Feedback.probe_signs
#print axioms Theory.EventGeometry.Feedback.phase_below
#print axioms Theory.EventGeometry.Feedback.probe_halves
#print axioms Theory.EventGeometry.Feedback.probe_last_half
#print axioms Theory.EventGeometry.Feedback.probe_recorded_vacuum
#print axioms Theory.EventGeometry.Feedback.probe_recorded_signs
#print axioms Theory.EventGeometry.Feedback.fringe_rises
#print axioms Theory.EventGeometry.Feedback.probe_fit
#print axioms Theory.EventGeometry.Feedback.probe_margin
#print axioms Theory.EventGeometry.Feedback.probe_curved_margin
#print axioms Theory.EventGeometry.Feedback.probe_open_margin
#print axioms Theory.EventGeometry.Feedback.probe_recorded_margin
#print axioms Theory.EventGeometry.Feedback.Pair.Coupled.cubic
#print axioms Theory.EventGeometry.Feedback.fringe_rises_late
#print axioms Theory.EventGeometry.Feedback.sixth_window
#print axioms Theory.EventGeometry.Feedback.later_phases
#print axioms Theory.EventGeometry.Feedback.later_rate
#print axioms Theory.EventGeometry.Feedback.later_forecast
#print axioms Theory.EventGeometry.Feedback.later_return
#print axioms Theory.EventGeometry.Feedback.probe_later_fit
#print axioms Theory.EventGeometry.Feedback.probe_later_vacuum
#print axioms Theory.EventGeometry.Feedback.probe_later_margin
#print axioms Theory.EventGeometry.Feedback.probe_later_curved_margin
#print axioms Theory.EventGeometry.Feedback.probe_later_open_margin
#print axioms Theory.EventGeometry.Feedback.next_return
#print axioms Theory.EventGeometry.Feedback.five_returns
#print axioms Theory.EventGeometry.Feedback.probe_later_halves
#print axioms Theory.EventGeometry.Feedback.probe_recorded_later_vacuum
#print axioms Theory.EventGeometry.Feedback.probe_recorded_later_margin
#print axioms Theory.EventGeometry.Feedback.probe_recorded_later_open_margin
#print axioms Theory.EventGeometry.Feedback.count_lower
#print axioms Theory.EventGeometry.Feedback.count_upper
#print axioms Theory.EventGeometry.Feedback.probe_matter_phase
#print axioms Theory.EventGeometry.Feedback.second_strict
#print axioms Theory.EventGeometry.Feedback.later_strict
#print axioms Theory.EventGeometry.Feedback.count_second
#print axioms Theory.EventGeometry.Feedback.count_later
#print axioms Theory.EventGeometry.Feedback.probe_count
#print axioms Theory.EventGeometry.Feedback.probe_curved_count
#print axioms Theory.EventGeometry.Feedback.probe_open_count
#print axioms Theory.EventGeometry.Feedback.probe_later_count
#print axioms Theory.EventGeometry.Feedback.probe_later_curved_count
#print axioms Theory.EventGeometry.Feedback.probe_later_open_count
#print axioms Theory.EventGeometry.Feedback.probe_later_counted_margin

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
