import FromAxioms.ArrayReadings
import FromAxioms.BathReadings
import FromAxioms.FlightReadings
import FromAxioms.GasReadings
import FromAxioms.HeatReadings
import FromAxioms.ReplicaReadings
import FromAxioms.ScaleReadings
import FromAxioms.SurfaceReadings
import FromAxioms.WeakReadings

/-!
# Audit the experiment-based derivations together

Run `lake lean CheckAssumptionReadings.lean` in this directory.
Each row names the main results for a TODO item and, where available,
the result that uses them. Lean checks all imported proofs and follows
the logical axioms used by each listed declaration. The physical
conditions of an experiment are explicit arguments of the theorems.
A clean audit does not establish those conditions in nature.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let groups : Array (String × Array Name) := #[
    ("jacobson-heat-law", #[
      ``FromAxioms.HeatReadings.jacobson_heat_law,
      ``FromAxioms.HeatReadings.einstein]),
    ("ryu-takayanagi", #[
      ``FromAxioms.ReplicaReadings.ryu_takayanagi,
      ``FromAxioms.ReplicaReadings.interval]),
    ("electroweak-parameters", #[
      ``FromAxioms.WeakReadings.electroweak_parameters,
      ``FromAxioms.WeakReadings.gauge_masses]),
    ("collider-response-scale", #[
      ``FromAxioms.ScaleReadings.collider_response_scale,
      ``FromAxioms.ScaleReadings.collider_bound]),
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
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for (key, names) in groups do
    if names.isEmpty then throwError "Missing proofs for {key}"
    for n in names do
      if seen.contains n then throwError "Duplicate proof {n}"
      seen := seen.insert n
      unless (env.find? n).any (fun info => info.isTheorem) do
        throwError "{key} has no theorem named {n}"
      for a in ← collectAxioms n do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "{key} uses unexpected axiom {a} via {n}"
      count := count + 1
    logInfo m!"{key} passed ({names.size} theorems)"
  logInfo m!"Checked {count} theorems across {groups.size} groups"
