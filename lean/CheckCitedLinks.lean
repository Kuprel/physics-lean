import FromAxioms.ActionScale
import FromAxioms.ChiralRegulator
import FromAxioms.VertexRules

/-!
# Proof-term checks for the thirteen citation arrows

Run from the Lean directory.

```sh
lake build FromAxioms.ActionScale FromAxioms.ChiralRegulator FromAxioms.VertexRules
lake env lean CheckCitedLinks.lean
```

The link labels follow the current IDs in `map/ID-changes.md`.
Each row names an upstream theorem and a downstream theorem. Search only
compiled bodies, including private helpers, and require a nonempty path.
Check the logical axioms used by each downstream theorem as well.

The endpoints below are specific results for the named subjects. Passing
this check does not promote the three citation boxes or assert that the
given spectral models and action terms exhaust their physical scope.
-/
open Lean Elab Command FromAxioms

run_cmd do
  let checks : Array (String × Name × Name) := #[
    ("free-spin-statistics>general-spin-statistics",
      ``SpinStatistics.causality_forces_statistics_and_antimatter, ``LocalSpin.statistics),
    ("charge-conservation>gauge-anomaly-cancellation",
      ``HigherSpin.spin_one_charge_conservation, ``ChiralRegulator.sums),
    ("charge-lie-algebra>gauge-anomaly-cancellation",
      ``Links.definite_charge_commutator, ``WardTraces.selection),
    ("universal-gravitational-coupling>gauge-anomaly-cancellation",
      ``HigherSpin.spin_two_equivalence_principle, ``ChiralRegulator.sums),
    ("gauge-anomaly-cancellation>charge-quantization-from-anomalies",
      ``ChiralRegulator.sums, ``ChiralRegulator.neutral_matter),
    ("charge-quantization-from-anomalies>leading-gravity-matter-action",
      ``Charges.charges_forced, ``VertexRules.nondifferentiated),
    ("charge-lie-algebra>leading-gravity-matter-action",
      ``Forces.charges_form_lie_algebra, ``CoupledAction.gauge_contraction),
    ("curved-spacetime-maxwell>leading-gravity-matter-action",
      ``Maxwell.charge_conservation, ``CoupledAction.current_conserved),
    ("einstein-equation-from-action>leading-gravity-matter-action",
      ``PalatiniVariation.equation, ``CoupledAction.coupled_iff),
    ("general-spin-statistics>leading-gravity-matter-action",
      ``LocalSpin.statistics, ``VertexRules.nondifferentiated),
    ("positive-energy-classification>leading-gravity-matter-action",
      ``AllParticles.all_particles, ``VertexRules.nondifferentiated),
    ("quantum-electrodynamics>leading-gravity-matter-action",
      ``QEDGauge.maxwell_dirac_gauge, ``CoupledAction.dirac_gauge),
    ("leading-gravity-matter-action>collider-gravity-bound",
      ``CoupledAction.combine, ``ActionScale.collider_bound)]
  let env ← getEnv
  for (label, source, target) in checks do
    for n in [source,target] do
      unless (env.find? n).any (·.isTheorem) do throwError "Expected a theorem at {n}"
    for a in ← collectAxioms target do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwError "Unexpected axiom {a} in {target}"
    let mut seen : NameSet := {}
    let mut todo := #[(target,[target])]
    let mut i := 0
    let mut found := false
    while i < todo.size && !found do
      let (n,path) := todo[i]!
      i := i + 1
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      let some body := ci.value? (allowOpaque := true) | continue
      for dep in body.getUsedConstants do
        unless (`FromAxioms).isPrefixOf (privateToUserName dep) do continue
        if dep == source then
          let names := (dep :: path).map (fun d => toString (privateToUserName d))
          IO.println (label ++ "  " ++ String.intercalate " → " names)
          found := true
          break
        unless seen.contains dep do todo := todo.push (dep,dep :: path)
    unless found do throwError "No compiled dependency from {target} to {source} for {label}"
  IO.println s!"Verified {checks.size} theorem dependencies"
