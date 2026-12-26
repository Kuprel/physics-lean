import math.CoupledSource
import math.GlobalClock
import math.RelationalCycles
import math.UntimedPlane
import math.AxiomScan

/-!
# Audit time, geometry and predictions from untimed quantum probabilities

Run the commands in `../docs/RelationalTime.md`. In addition to printing the
dependencies of selected results, check all imported project declarations,
including definitions and private helpers, for unexpected axioms.
-/

#print axioms Theory.JacobiEvolution.Relational.normalized
#print axioms Theory.JacobiEvolution.Relational.transition_formula
#print axioms Theory.JacobiEvolution.Relational.sample_eq
#print axioms Theory.JacobiEvolution.Relational.Record.valid_iff
#print axioms Theory.JacobiEvolution.Relational.unit_area
#print axioms Theory.JacobiEvolution.Relational.Describes.before
#print axioms Theory.JacobiEvolution.Relational.Describes.elapsed
#print axioms Theory.JacobiEvolution.Relational.Describes.recovery
#print axioms Theory.JacobiEvolution.Relational.some_branch
#print axioms Theory.JacobiEvolution.Relational.Graph.realize
#print axioms Theory.JacobiEvolution.Relational.Describes.read_coefficient
#print axioms Theory.JacobiEvolution.Relational.Compatible.realized
#print axioms Theory.JacobiEvolution.Relational.clock_iff
#print axioms Theory.JacobiEvolution.Relational.close_returns
#print axioms Theory.JacobiEvolution.Relational.no_uniform_error_bound
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.timelike_launch
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.snapshot_eq
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.baseline
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.read_radius
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.scalar_from_record
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.read_time
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.untimed_iff
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.constant_base
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.example_record
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.repeated
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.same_phase
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.joint_injective
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.joint_radius
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.joint_time
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.change_units

#print axioms Theory.EinsteinGeometry.Wave.Untimed.on_axis
#print axioms Theory.EinsteinGeometry.Wave.Untimed.slice_value
#print axioms Theory.EinsteinGeometry.Wave.Untimed.metric_iff
#print axioms Theory.EinsteinGeometry.Wave.Untimed.common_branch

#print axioms Theory.JacobiEvolution.Coupled.normalized
#print axioms Theory.JacobiEvolution.Coupled.readout
#print axioms Theory.JacobiEvolution.Coupled.area
#print axioms Theory.JacobiEvolution.Coupled.Describes.sweep_eq
#print axioms Theory.JacobiEvolution.Coupled.Describes.elapsed
#print axioms Theory.JacobiEvolution.Coupled.some_branch
#print axioms Theory.JacobiEvolution.Coupled.Describes.recovery
#print axioms Theory.JacobiEvolution.Coupled.Test.realize
#print axioms Theory.JacobiEvolution.Coupled.coupled_iff
#print axioms Theory.JacobiEvolution.Coupled.transition_unique
#print axioms Theory.JacobiEvolution.Coupled.predict_iff

#print axioms Theory.JacobiEvolution.Coupled.Atlas.loop_iff
#print axioms Theory.JacobiEvolution.Coupled.Atlas.atlas_iff
#print axioms Theory.JacobiEvolution.Coupled.Atlas.global_iff
#print axioms Theory.JacobiEvolution.Coupled.Atlas.complete_cover

#print axioms Theory.EinsteinGeometry.Wave.Coupled.on_axis
#print axioms Theory.EinsteinGeometry.Wave.Coupled.metric_iff
#print axioms Theory.EinsteinGeometry.Wave.Coupled.source_iff
#print axioms Theory.EinsteinGeometry.Wave.Coupled.measured_power
#print axioms Theory.EinsteinGeometry.Wave.Coupled.coupling_iff
#print axioms Theory.EinsteinGeometry.Wave.Coupled.trace_nonneg
#print axioms Theory.EinsteinGeometry.Wave.Coupled.calibrated
#print axioms Theory.EinsteinGeometry.Wave.Coupled.turning_vacuum
#print axioms Theory.EinsteinGeometry.Wave.Coupled.turning_realized
#print axioms Theory.EinsteinGeometry.Wave.Coupled.global_prediction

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
