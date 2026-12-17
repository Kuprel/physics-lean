import FromAxioms.ArrayReadings
import FromAxioms.BathReadings
import FromAxioms.BlackHoleReadings
import FromAxioms.ComponentReadings
import FromAxioms.FlightReadings
import FromAxioms.GasReadings
import FromAxioms.GaussianReadings
import FromAxioms.HeatReadings
import FromAxioms.HistoryReadings
import FromAxioms.HorizonModes
import FromAxioms.InteriorReadings
import FromAxioms.KillingReadings
import FromAxioms.KruskalReadings
import FromAxioms.LehmannReadings
import FromAxioms.MassBins
import FromAxioms.MaxwellReadings
import FromAxioms.ModeReadings
import FromAxioms.PacketContinuity
import FromAxioms.PairReadings
import FromAxioms.ReplicaReadings
import FromAxioms.ScalarPatches
import FromAxioms.ScalarScaling
import FromAxioms.ScaleReadings
import FromAxioms.SchwarzschildPackets
import FromAxioms.SliceReadings
import FromAxioms.SurfaceReadings
import FromAxioms.WeakReadings
import FromAxioms.WedgeReadings

/-!
# Audit the experiment-based derivations together

Run `lake lean CheckAssumptionReadings.lean` in this directory.
Each row names the main results for a TODO item and, where available,
the result that uses them. The audit also checks every theorem in the
experiment modules, including private and generated helpers. The physical
conditions of an experiment are explicit arguments of the theorems.
The source check requires explicit predicates for the measurements.
A clean audit does not establish those conditions in nature.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let groups : Array (String × Array Name) := #[
    ("free-field-modes", #[
      ``FromAxioms.ModeReadings.free_field_modes,
      ``FromAxioms.ModeReadings.exchange,
      ``FromAxioms.MaxwellReadings.maxwell,
      ``FromAxioms.MassBins.recover,
      ``FromAxioms.LehmannReadings.kallen_lehmann,
      ``FromAxioms.LehmannReadings.projection,
      ``FromAxioms.LehmannReadings.recover_masses,
      ``FromAxioms.LehmannReadings.identify,
      ``FromAxioms.InteriorReadings.reeh_schlieder,
      ``FromAxioms.SliceReadings.rigidity]),
    ("stationary-horizon-correlator", #[
      ``FromAxioms.HorizonModes.boundary,
      ``FromAxioms.KillingReadings.state,
      ``FromAxioms.KruskalReadings.stationary_horizon_correlator,
      ``FromAxioms.KruskalReadings.hawking,
      ``FromAxioms.SchwarzschildPackets.both_exteriors,
      ``FromAxioms.SchwarzschildPackets.line_invariant,
      ``FromAxioms.ScalarPatches.recover,
      ``FromAxioms.ScalarScaling.shape,
      ``FromAxioms.PacketContinuity.strong,
      ``FromAxioms.PacketContinuity.line,
      ``FromAxioms.BlackHoleReadings.hartle_hawking,
      ``FromAxioms.BlackHoleReadings.common_state,
      ``FromAxioms.BlackHoleReadings.detected,
      ``FromAxioms.BlackHoleReadings.hawking]),
    ("jacobson-heat-law", #[
      ``FromAxioms.HeatReadings.jacobson_heat_law,
      ``FromAxioms.HeatReadings.einstein]),
    ("ryu-takayanagi", #[
      ``FromAxioms.ReplicaReadings.ryu_takayanagi,
      ``FromAxioms.ReplicaReadings.interval]),
    ("interacting-field-model", #[
      ``FromAxioms.ComponentReadings.interacting_field_model]),
    ("paired-field-access", #[
      ``FromAxioms.PairReadings.paired_field_access,
      ``FromAxioms.PairReadings.exchange,
      ``FromAxioms.PairReadings.exchange_from_readings]),
    ("spacelike-field-tests", #[
      ``FromAxioms.ComponentReadings.spacelike_field_tests]),
    ("convergent-laboratory-data", #[
      ``FromAxioms.HistoryReadings.convergent_laboratory_data,
      ``FromAxioms.HistoryReadings.reconstruct,
      ``FromAxioms.HistoryReadings.vacuum]),
    ("history-translation-spectra", #[
      ``FromAxioms.HistoryReadings.history_translation_spectra,
      ``FromAxioms.HistoryReadings.cluster]),
    ("electroweak-parameters", #[
      ``FromAxioms.WeakReadings.electroweak_parameters,
      ``FromAxioms.WeakReadings.gauge_masses]),
    ("collider-response-scale", #[
      ``FromAxioms.ScaleReadings.collider_response_scale,
      ``FromAxioms.ScaleReadings.collider_bound]),
    ("scalar-wedge-vacuum", #[
      ``FromAxioms.GaussianReadings.reconstruct,
      ``FromAxioms.WedgeReadings.scalar_wedge_vacuum,
      ``FromAxioms.WedgeReadings.temperature]),
    ("stationary-horizon-geometry", #[
      ``FromAxioms.SurfaceReadings.stationary_horizon_geometry,
      ``FromAxioms.SurfaceReadings.area_law]),
    ("neutral-decay-model", #[
      ``FromAxioms.WeakReadings.neutral_decay_model,
      ``FromAxioms.WeakReadings.total_width]),
    ("radiation-background", #[
      ``FromAxioms.BathReadings.radiation_background,
      ``FromAxioms.BathReadings.freeze_bound]),
    ("boltzmann-equation", #[
      ``FromAxioms.FlightReadings.boltzmann_equation,
      ``FromAxioms.FlightReadings.entropy_production]),
    ("gas-sheet-controls", #[
      ``FromAxioms.GasReadings.gas_sheet_controls,
      ``FromAxioms.GasReadings.bound]),
    ("radiation-profile", #[
      ``FromAxioms.HeatReadings.radiation_profile]),
    ("radiation-cut", #[
      ``FromAxioms.HeatReadings.radiation_cut,
      ``FromAxioms.HeatReadings.entropy_bounds]),
    ("chiral-measure-invariance", #[
      ``FromAxioms.ArrayReadings.chiral_measure_invariance,
      ``FromAxioms.ArrayReadings.sums]),
    ("chiral-flux-balance", #[
      ``FromAxioms.ArrayReadings.chiral_flux_balance,
      ``FromAxioms.ArrayReadings.flux_family]),
    ("frame-detector-sources", #[
      ``FromAxioms.ArrayReadings.frame_detector_sources,
      ``FromAxioms.ArrayReadings.detector_family])]
  unless groups.size == 22 do throwError "Expected 22 experiment groups"
  let env ← getEnv
  let mut keys : Array String := #[]
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  let mut count : Nat := 0
  for (key, names) in groups do
    if keys.contains key then throwError "Repeated experiment {key}"
    keys := keys.push key
    if names.isEmpty then throwError "Missing proofs for {key}"
    for n in names do
      if seen.contains n then throwError "Duplicate proof {n}"
      seen := seen.insert n
      modules := modules.insert n.getPrefix
      unless (env.find? n).any (fun info => info.isTheorem) do
        throwError "{key} has no theorem named {n}"
      for a in ← collectAxioms n do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "{key} uses unexpected axiom {a} via {n}"
      count := count + 1
    logInfo m!"{key} passed ({names.size} theorems)"
  logInfo m!"Checked {count} theorems across {groups.size} groups"
  -- An experimental condition must be a predicate, never a postulate.
  let readings : Array Name := #[
    ``FromAxioms.SourceNode.A19.bath,
    ``FromAxioms.SourceNode.A19.chiralTest,
    ``FromAxioms.SourceNode.A19.clockScan,
    ``FromAxioms.SourceNode.A19.componentScan,
    ``FromAxioms.SourceNode.A19.distantReading,
    ``FromAxioms.SourceNode.A19.doublet,
    ``FromAxioms.SourceNode.A19.flights,
    ``FromAxioms.SourceNode.A19.gasBeam,
    ``FromAxioms.SourceNode.A19.heavyTest,
    ``FromAxioms.SourceNode.A19.historyWords,
    ``FromAxioms.SourceNode.A19.horizonChart,
    ``FromAxioms.SourceNode.A19.horizonModes,
    ``FromAxioms.SourceNode.A19.horizonPackets,
    ``FromAxioms.SourceNode.A19.interiorSources,
    ``FromAxioms.SourceNode.A19.kruskalProbes,
    ``FromAxioms.SourceNode.A19.localHorizon,
    ``FromAxioms.SourceNode.A19.massCounter,
    ``FromAxioms.SourceNode.A19.neutralPairs,
    ``FromAxioms.SourceNode.A19.pairedPulses,
    ``FromAxioms.SourceNode.A19.pairedSites,
    ``FromAxioms.SourceNode.A19.phaseReturn,
    ``FromAxioms.SourceNode.A19.photonPulses,
    ``FromAxioms.SourceNode.A19.radiationScan,
    ``FromAxioms.SourceNode.A19.radiationWindow,
    ``FromAxioms.SourceNode.A19.refinement,
    ``FromAxioms.SourceNode.A19.replica,
    ``FromAxioms.SourceNode.A19.resolutions,
    ``FromAxioms.SourceNode.A19.scalarPackets,
    ``FromAxioms.SourceNode.A19.scalarPatches,
    ``FromAxioms.SourceNode.A19.shellMeter,
    ``FromAxioms.SourceNode.A19.shiftComparison,
    ``FromAxioms.SourceNode.A19.sliceSources,
    ``FromAxioms.SourceNode.A19.spacelikeScan,
    ``FromAxioms.SourceNode.A19.surface,
    ``FromAxioms.SourceNode.A19.translatedSources]
  let mut prefixes := modules
  for n in readings do
    let some ci := env.find? n | throwError "Missing source predicate {n}"
    match ci with
    | .defnInfo _ | .inductInfo _ => pure ()
    | _ => throwError "Expected a definition or structure for {n}"
    let predicate ← liftTermElabM do
      Lean.Meta.forallTelescope ci.type fun _ result => pure result.isProp
    unless predicate do throwError "{n} must be a proposition after its parameters"
    prefixes := prefixes.insert n
  logInfo m!"Checked {readings.size} experimental predicates"
  let mut extra : Array Name := #[]
  for mod in env.header.modules, data in env.header.moduleData do
    unless modules.contains mod.module do continue
    for name in data.constNames, ci in data.constants do
      if seen.contains name then continue
      seen := seen.insert name
      match ci with
      | .thmInfo _ => extra := extra.push name
      | .axiomInfo _ => throwError "Unexpected axiom declaration {name}"
      | _ => pure ()
  -- Also cover declarations elaborated together in this file.
  for (name, ci) in env.constants.map₂.toList do
    if seen.contains name then continue
    let mut ns := (privateToUserName name).getPrefix
    while !ns.isAnonymous && !prefixes.contains ns do ns := ns.getPrefix
    if ns.isAnonymous then continue
    match ci with
    | .thmInfo _ => extra := extra.push name
    | .axiomInfo _ => throwError "Unexpected axiom declaration {name}"
    | _ => pure ()
  for n in extra do
    for a in ← collectAxioms n do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwError "Unexpected axiom {a} via {n}"
  logInfo m!"Checked {extra.size} additional theorem declarations"
