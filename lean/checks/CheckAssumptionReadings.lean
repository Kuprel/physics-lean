import math.GaussianReadings
import math.HorizonModes
import math.KruskalReadings
import math.PacketContinuity
import math.PhotonEquations
import math.ScalarScaling
import math.SchwarzschildPackets
import physics.ArrayReadings
import physics.Axioms
import physics.BathReadings
import physics.BlackHoleReadings
import physics.ComponentReadings
import physics.ExperimentalConditions
import physics.FlightReadings
import physics.GasReadings
import physics.HeatReadings
import physics.HistoryReadings
import physics.InteriorReadings
import physics.KillingReadings
import physics.LehmannReadings
import physics.MassBins
import physics.MaxwellReadings
import physics.ModeReadings
import physics.PairReadings
import physics.ReplicaReadings
import physics.ScaleReadings
import physics.SliceReadings
import physics.SurfaceReadings
import physics.WeakReadings
import physics.WedgeReadings
import math.AxiomScan

/-!
# Audit the experiment-based derivations together

Run `lake lean checks/CheckAssumptionReadings.lean` from the Lean project root.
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
      ``Theory.ModeReadings.free_field_modes,
      ``Theory.ModeReadings.exchange,
      ``Theory.FieldPolynomials.moment_wick,
      ``Theory.FieldPolynomials.moment_limit,
      ``Theory.MaxwellReadings.poincare,
      ``Theory.MaxwellReadings.photon_moments,
      ``Theory.MaxwellReadings.spacelike_correlations,
      ``Theory.MaxwellReadings.divergence_zero,
      ``Theory.MaxwellReadings.frameReadout_iff,
      ``Theory.MaxwellReadings.mode_laws,
      ``Theory.MaxwellReadings.gram_positive,
      ``Theory.MaxwellReadings.commute_domains_iff,
      ``Theory.MaxwellReadings.photon_vacuum,
      ``Theory.MaxwellReadings.photon_unitaries,
      ``Theory.MaxwellReadings.Differential.maxwell,
      ``Theory.MaxwellReadings.Differential.massless,
      ``Theory.MaxwellReadings.hilbert_commutation,
      ``Theory.MaxwellReadings.hilbert_equation,
      ``Theory.MaxwellReadings.free_maxwell,
      ``Theory.MaxwellReadings.free_vacuum,
      ``Theory.MaxwellReadings.spacelike_commutation,
      ``Theory.MaxwellReadings.interference,
      ``Theory.MaxwellReadings.ordered_vacuum,
      ``Theory.MaxwellReadings.LightKernel.exchange,
      ``Theory.MaxwellReadings.LightKernel.null_pairing,
      ``Theory.MaxwellReadings.PhotonCone.invariant,
      ``Theory.MaxwellReadings.implements_packet,
      ``Theory.MaxwellReadings.packet_invariant,
      ``Theory.MaxwellReadings.maxwell,
      ``Theory.MassBins.recover,
      ``Theory.HistoryReadings.resolution,
      ``Theory.WindowSupport.nonnegative_on_signal,
      ``Theory.HistoryStatistics.energy_floor,
      ``Theory.LehmannReadings.kallen_lehmann,
      ``Theory.LehmannReadings.projection,
      ``Theory.LehmannReadings.recover_masses,
      ``Theory.LehmannReadings.identify,
      ``Theory.InteriorReadings.reeh_schlieder,
      ``Theory.SliceReadings.rigidity]),
    ("stationary-horizon-correlator", #[
      ``Theory.HorizonModes.boundary,
      ``Theory.KillingReadings.state,
      ``Theory.KruskalReadings.stationary_horizon_correlator,
      ``Theory.KruskalReadings.hawking,
      ``Theory.SchwarzschildPackets.both_exteriors,
      ``Theory.SchwarzschildPackets.line_invariant,
      ``Theory.ScalarPatches.recover,
      ``Theory.ScalarScaling.shape,
      ``Theory.PacketContinuity.strong,
      ``Theory.PacketContinuity.line,
      ``Theory.BlackHoleReadings.hartle_hawking,
      ``Theory.BlackHoleReadings.common_state,
      ``Theory.BlackHoleReadings.detected,
      ``Theory.BlackHoleReadings.hawking]),
    ("jacobson-heat-law", #[
      ``Theory.HeatReadings.jacobson_heat_law,
      ``Theory.HeatReadings.einstein]),
    ("ryu-takayanagi", #[
      ``Theory.ReplicaReadings.ryu_takayanagi,
      ``Theory.ReplicaReadings.interval]),
    ("interacting-field-model", #[
      ``Theory.ComponentReadings.interacting_field_model]),
    ("paired-field-access", #[
      ``Theory.PairReadings.paired_field_access,
      ``Theory.PairReadings.exchange,
      ``Theory.PairReadings.exchange_from_readings]),
    ("spacelike-field-tests", #[
      ``Theory.ComponentReadings.spacelike_field_tests]),
    ("convergent-laboratory-data", #[
      ``Theory.HistoryReadings.convergent_laboratory_data,
      ``Theory.HistoryReadings.reconstruct,
      ``Theory.HistoryReadings.vacuum]),
    ("history-translation-spectra", #[
      ``Theory.HistoryReadings.history_translation_spectra,
      ``Theory.HistoryReadings.cluster]),
    ("electroweak-parameters", #[
      ``Theory.WeakReadings.electroweak_parameters,
      ``Theory.WeakReadings.gauge_masses]),
    ("collider-response-scale", #[
      ``Theory.ScaleReadings.collider_response_scale,
      ``Theory.ScaleReadings.collider_bound]),
    ("scalar-wedge-vacuum", #[
      ``Theory.GaussianReadings.reconstruct,
      ``Theory.WedgeReadings.scalar_wedge_vacuum,
      ``Theory.WedgeReadings.temperature]),
    ("stationary-horizon-geometry", #[
      ``Theory.SurfaceReadings.stationary_horizon_geometry,
      ``Theory.SurfaceReadings.area_law]),
    ("neutral-decay-model", #[
      ``Theory.WeakReadings.neutral_decay_model,
      ``Theory.WeakReadings.total_width]),
    ("radiation-background", #[
      ``Theory.BathReadings.radiation_background,
      ``Theory.BathReadings.freeze_bound]),
    ("boltzmann-equation", #[
      ``Theory.FlightReadings.boltzmann_equation,
      ``Theory.FlightReadings.entropy_production]),
    ("gas-sheet-controls", #[
      ``Theory.GasReadings.gas_sheet_controls,
      ``Theory.GasReadings.bound]),
    ("radiation-profile", #[
      ``Theory.HeatReadings.radiation_profile]),
    ("radiation-cut", #[
      ``Theory.HeatReadings.radiation_cut,
      ``Theory.HeatReadings.entropy_bounds]),
    ("chiral-measure-invariance", #[
      ``Theory.ArrayReadings.chiral_measure_invariance,
      ``Theory.ArrayReadings.sums]),
    ("chiral-flux-balance", #[
      ``Theory.ArrayReadings.chiral_flux_balance,
      ``Theory.ArrayReadings.flux_family]),
    ("frame-detector-sources", #[
      ``Theory.ArrayReadings.frame_detector_sources,
      ``Theory.ArrayReadings.detector_family])]
  unless groups.size == 22 do throwError "Expected 22 experiment groups"
  let env ← getEnv
  let axiomsOf ← Theory.axiomScan env
  let mut keys : Array String := #[]
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  let mut prefixes : NameSet := {}
  let mut count : Nat := 0
  for (key, names) in groups do
    if keys.contains key then throwError "Repeated experiment {key}"
    keys := keys.push key
    if names.isEmpty then throwError "Missing proofs for {key}"
    for n in names do
      if seen.contains n then throwError "Duplicate proof {n}"
      seen := seen.insert n
      prefixes := prefixes.insert n.getPrefix
      let some origin ← findModuleOf? n | throwError "No module for {n}"
      modules := modules.insert origin
      let other := Name.str `math origin.getString!
      if (env.getModuleIdx? other).isSome then modules := modules.insert other
      unless (env.find? n).any (fun info => info.isTheorem) do
        throwError "{key} has no theorem named {n}"
      for a in ← axiomsOf n do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "{key} uses unexpected axiom {a} via {n}"
      count := count + 1
    logInfo m!"{key} passed ({names.size} theorems)"
  logInfo m!"Checked {count} theorems across {groups.size} groups"
  -- An experimental condition must be a predicate, never a postulate.
  let table := include_str "../results.tsv"
  let mut readings : Array Name := #[]
  let mut laws := 0
  for line in table.splitOn "\n" do
    if !line.startsWith "A" && !line.startsWith "E" then continue
    let [tag, name, file, _] := line.splitOn "\t" | throwError "Malformed physical source {line}"
    let isLaw := tag.startsWith "A"
    let family := if isLaw then "Axioms" else "ExperimentalConditions"
    if isLaw then laws := laws + 1
    unless name == "Theory." ++ family ++ "." ++ tag && file == "physics/" ++ family ++ ".lean" do
      throwError "Incorrect declaration or file for {tag}"
    readings := readings.push name.toName
  if laws == 0 || laws == readings.size then
    throwError "Expected both general laws and experimental conditions in the registry"
  for n in readings do
    let some ci := env.find? n | throwError "Missing source predicate {n}"
    match ci with
    | .defnInfo _ | .inductInfo _ => pure ()
    | _ => throwError "Expected a definition or structure for {n}"
    let predicate ← liftTermElabM do
      Lean.Meta.forallTelescope ci.type fun _ result => pure result.isProp
    unless predicate do throwError "{n} must be a proposition after its parameters"
    prefixes := prefixes.insert n
  logInfo m!"Checked {laws} general laws and {readings.size - laws} experimental conditions"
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
    for a in ← axiomsOf n do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwError "Unexpected axiom {a} via {n}"
  logInfo m!"Checked {extra.size} additional theorem declarations"
