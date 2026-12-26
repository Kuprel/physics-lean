import math.EinsteinPacketTest
import math.OverlapSignature
import math.ProbabilitySource
import math.TimelikePacketScale
import math.WaveSampling
import math.AxiomScan

/-!
# Audit the Gaussian probe and its geometric applications

Build the imports with the commands in `../docs/ProbabilityGeometry.md`, then run
`lake env lean checks/CheckTidalProbes.lean` in the Lean project directory.
The audit includes definitions, private helpers and the imported math modules.
-/

#print axioms Theory.JacobiEvolution.Tidal.force_of_jet
#print axioms Theory.JacobiEvolution.Tidal.power_formula
#print axioms Theory.JacobiEvolution.Tidal.local_recovery
#print axioms Theory.JacobiEvolution.identifies_iff
#print axioms Theory.JacobiEvolution.optimal_count
#print axioms Theory.EinsteinGeometry.Wave.Profiles.three_iff_metric
#print axioms Theory.EinsteinGeometry.Wave.Profiles.two_fail
#print axioms Theory.EinsteinGeometry.Wave.Profiles.time_gap
#print axioms Theory.EinsteinGeometry.Wave.Profiles.sampling_iff
#print axioms Theory.EinsteinGeometry.Wave.Profiles.polarization_hidden
#print axioms Theory.JacobiEvolution.focused_packet
#print axioms Theory.EinsteinGeometry.NullPacket.launch
#print axioms Theory.EinsteinGeometry.NullPacket.response_ricci
#print axioms Theory.EinsteinGeometry.NullPacket.einstein_iff
#print axioms Theory.EinsteinGeometry.NullPacket.selected_iff
#print axioms Theory.OverlapGeometry.no_negative_direction
#print axioms Theory.JacobiEvolution.Width.Admissible.realized
#print axioms Theory.JacobiEvolution.Width.Admissible.unique
#print axioms Theory.JacobiEvolution.overlap_eq
#print axioms Theory.JacobiEvolution.Record.consistent_iff
#print axioms Theory.EinsteinGeometry.Wave.Plane.null_ray
#print axioms Theory.EinsteinGeometry.Wave.Plane.on_axis
#print axioms Theory.EinsteinGeometry.Wave.Plane.lorentzian
#print axioms Theory.EinsteinGeometry.Wave.Plane.metric_iff
#print axioms Theory.EinsteinGeometry.Wave.Profiles.plane_metric
#print axioms Theory.EinsteinGeometry.Wave.Profiles.source_iff
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.same_launch
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.identical
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.common_launch
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.no_decoder
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.timelike_launch
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.recovers
#print axioms Theory.EinsteinGeometry.NullPacket.Radius.radius_unique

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
