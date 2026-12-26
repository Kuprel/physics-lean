import math.EventAreaGates
import physics.EventClockMarker
import math.EventEchoEnergy
import math.EventEchoSource
import math.EventShellClocks
import math.EventClockMatter
import math.AxiomScan

/-!
# Clock, light and inner-area tests including the full local import closure
-/

#print axioms Theory.EventGeometry.Spherical.Chart.mixed
#print axioms Theory.EventGeometry.Spherical.source_at
#print axioms Theory.EventGeometry.Spherical.Exterior.bound
#print axioms Theory.EventGeometry.Spherical.Exterior.saturates
#print axioms Theory.EventGeometry.Spherical.Exterior.dichotomy
#print axioms Theory.EventGeometry.Spherical.Fits.area_rigidity
#print axioms Theory.EventGeometry.Spherical.Fits.area_order
#print axioms Theory.EventGeometry.Spherical.Fits.example_area
#print axioms Theory.EventGeometry.Spherical.Fits.two_skies
#print axioms Theory.EventGeometry.Spherical.Fits.entire_exterior
#print axioms Theory.EventGeometry.Spherical.Fits.every_orbit
#print axioms Theory.EventGeometry.Spherical.Fits.third_clock
#print axioms Theory.EventGeometry.Spherical.three_realized
#print axioms Theory.EventGeometry.Spherical.Layer.ambiguity
#print axioms Theory.EventGeometry.Spherical.Layer.all_times
#print axioms Theory.EventGeometry.Spherical.Layer.all_directions
#print axioms Theory.EventGeometry.Spherical.Layer.not_dominant
#print axioms Theory.EventGeometry.Spherical.Twin.dominant
#print axioms Theory.EventGeometry.Spherical.Twin.identical
#print axioms Theory.EventGeometry.Spherical.Twin.area_error
#print axioms Theory.EventGeometry.Spherical.Twin.fraction
#print axioms Theory.EventGeometry.Spherical.Twin.two_angles
#print axioms Theory.EventGeometry.Spherical.Twin.normalized
#print axioms Theory.EventGeometry.Spherical.Exterior.hidden_interval
#print axioms Theory.EventGeometry.Spherical.Shared.history
#print axioms Theory.EventGeometry.Spherical.Shared.sky
#print axioms Theory.EventGeometry.Spherical.Fits.area_iff
#print axioms Theory.EventGeometry.Spherical.Fits.with_light_iff
#print axioms Theory.EventGeometry.Spherical.Fits.alternatives
#print axioms Theory.EventGeometry.Spherical.Fits.complete_test
#print axioms Theory.EventGeometry.Spherical.Site.replica
#print axioms Theory.EventGeometry.Spherical.Fits.single
#print axioms Theory.EventGeometry.Spherical.Fits.criterion
#print axioms Theory.EventGeometry.Spherical.Fits.decision
#print axioms Theory.EventGeometry.Spherical.Fits.area_interval
#print axioms Theory.EventGeometry.Spherical.Fits.forty_area
#print axioms Theory.EventGeometry.Spherical.Fits.forty_skies
#print axioms Theory.EventGeometry.Spherical.Fits.forty_ppm
#print axioms Theory.EventGeometry.Spherical.ideal_degrees
#print axioms Theory.EventGeometry.Spherical.Axes.errors
#print axioms Theory.EventGeometry.Spherical.Trial.from_logs
#print axioms Theory.EventGeometry.Spherical.Trial.from_absolute
#print axioms Theory.EventGeometry.Spherical.Seen.positive_precision
#print axioms Theory.EventGeometry.Spherical.Trial.Limits.forty
#print axioms Theory.EventGeometry.Spherical.Fits.area_from_tables
#print axioms Theory.EventGeometry.Spherical.Fits.light_from_tables
#print axioms Theory.EventGeometry.Spherical.Fits.two_clock_test
#print axioms Theory.EventGeometry.Spherical.Normal.law
#print axioms Theory.EventGeometry.Spherical.Normal.exact_pair
#print axioms Theory.EventGeometry.Spherical.Fits.normal_prediction
#print axioms Theory.EventGeometry.Spherical.normal_realized
#print axioms Theory.EventGeometry.Spherical.Normal.from_tables
#print axioms Theory.EventGeometry.Spherical.Optics.assemble
#print axioms Theory.EventGeometry.Spherical.Optics.passes
#print axioms Theory.EventGeometry.Spherical.Optics.circular
#print axioms Theory.EventGeometry.Spherical.Optics.threshold
#print axioms Theory.EventGeometry.Spherical.Optics.critical_rate
#print axioms Theory.EventGeometry.Spherical.Optics.Critical.one_turn
#print axioms Theory.EventGeometry.Spherical.Optics.Flash.both
#print axioms Theory.EventGeometry.Spherical.Optics.Flash.delays
#print axioms Theory.EventGeometry.Spherical.Optics.Flash.radius
#print axioms Theory.EventGeometry.Spherical.Optics.Flash.two_probabilities
#print axioms Theory.EventGeometry.Spherical.Optics.Flash.pair_test
#print axioms Theory.EventGeometry.Spherical.Optics.Flash.decision
#print axioms Theory.EventGeometry.Spherical.Optics.hidden_below
#print axioms Theory.EventGeometry.Spherical.Optics.Receiver.finite_interval
#print axioms Theory.EventGeometry.Spherical.Optics.Flash.from_tables
#print axioms Theory.EventGeometry.Spherical.Optics.Flash.quantum_from_tables
#print axioms Theory.EventGeometry.Spherical.Optics.Flash.separation
#print axioms Theory.EventGeometry.Spherical.Optics.joint_realization
#print axioms Theory.EventGeometry.Spherical.Site.late
#print axioms Theory.EventGeometry.Spherical.Optics.Spacing.untimed
#print axioms Theory.EventGeometry.Spherical.Radial.Jet.mixed
#print axioms Theory.EventGeometry.Spherical.Radial.Frame.tidal
#print axioms Theory.EventGeometry.Spherical.Radial.Frame.at_equator
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.delays
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.both
#print axioms Theory.EventGeometry.Spherical.Radial.Match.reconstruction
#print axioms Theory.EventGeometry.Spherical.Radial.Match.compare
#print axioms Theory.EventGeometry.Spherical.Radial.Shell.ambiguity
#print axioms Theory.EventGeometry.Spherical.Radial.Shell.all_fractions
#print axioms Theory.EventGeometry.Spherical.Radial.Shell.change_of_class
#print axioms Theory.EventGeometry.Spherical.Radial.Shell.common_areas
#print axioms Theory.EventGeometry.Spherical.Radial.Shell.no_area
#print axioms Theory.EventGeometry.Spherical.Radial.Echo.Survey.reconstruction
#print axioms Theory.EventGeometry.Spherical.Radial.Echo.Survey.unique
#print axioms Theory.EventGeometry.Spherical.Radial.Echo.Survey.tensor
#print axioms Theory.EventGeometry.Spherical.Radial.Echo.Survey.null_iff
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.tends_zero
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.bound
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.interior_vacuum
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.table
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.finite_table
#print axioms Theory.EventGeometry.Spherical.Radial.Factor.late_bounds
#print axioms Theory.EventGeometry.Spherical.Radial.Clocks.Survey.rate
#print axioms Theory.EventGeometry.Spherical.Radial.Clocks.Survey.ratio
#print axioms Theory.EventGeometry.Spherical.Radial.Clocks.Survey.scale_limit
#print axioms Theory.EventGeometry.Spherical.Radial.Clocks.Survey.reconstruction
#print axioms Theory.EventGeometry.Spherical.Radial.Clocks.Survey.unique
#print axioms Theory.EventGeometry.Spherical.Radial.Clocks.Survey.ceiling_area
#print axioms Theory.EventGeometry.Spherical.Radial.Shell.sharp
#print axioms Theory.EventGeometry.Spherical.Radial.Clocks.Survey.tensor
#print axioms Theory.EventGeometry.Spherical.Radial.Halo.strict
#print axioms Theory.EventGeometry.Spherical.Radial.Halo.omitted
#print axioms Theory.EventGeometry.Spherical.Radial.Halo.angular
#print axioms Theory.EventGeometry.Spherical.Radial.Clocks.Target.bands
#print axioms Theory.EventGeometry.Spherical.Radial.Clocks.Survey.selected
#print axioms Theory.EventGeometry.Spherical.Radial.Clocks.example_selected
#print axioms Theory.EventGeometry.Orbital.Solver.gap_test
#print axioms Theory.EventGeometry.Orbital.Solver.gain_test
#print axioms Theory.EventGeometry.Orbital.Solver.stable_test
#print axioms Theory.JacobiEvolution.Coupled.Full.RowError.blocks
#print axioms Theory.JacobiEvolution.Coupled.Full.Close.tide_bound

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
