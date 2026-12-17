import FromAxioms.ArrayReadings
import FromAxioms.BathReadings
import FromAxioms.FlightReadings
import FromAxioms.GasReadings
import FromAxioms.GaussianReadings
import FromAxioms.HeatReadings
import FromAxioms.HistoryReadings
import FromAxioms.InteriorReadings
import FromAxioms.LehmannReadings
import FromAxioms.MassBins
import FromAxioms.MaxwellReadings
import FromAxioms.ModeReadings
import FromAxioms.ReplicaReadings
import FromAxioms.ScaleReadings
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
    ("jacobson-heat-law", #[
      ``FromAxioms.HeatReadings.jacobson_heat_law,
      ``FromAxioms.HeatReadings.einstein]),
    ("ryu-takayanagi", #[
      ``FromAxioms.ReplicaReadings.ryu_takayanagi,
      ``FromAxioms.ReplicaReadings.interval]),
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
  unless groups.size == 18 do throwError "Expected 18 experiment groups"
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
    while !ns.isAnonymous && !modules.contains ns do ns := ns.getPrefix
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
