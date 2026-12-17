import FromAxioms.TorusReadings
import FromAxioms.NeutralSpectrum
import FromAxioms.GaugeCurvature
import FromAxioms.EinsteinFrame
import FromAxioms.LeadingOperators
import FromAxioms.DiracVariation
import FromAxioms.HeavySector

/-!
# Proof-term checks for the thirteen citation arrows

Run from the Lean directory.

```sh
lake build FromAxioms.TorusReadings FromAxioms.NeutralSpectrum FromAxioms.GaugeCurvature FromAxioms.EinsteinFrame \
  FromAxioms.LeadingOperators FromAxioms.DiracVariation FromAxioms.HeavySector
lake env lean CheckCitedLinks.lean
```

Rows follow the links involving cited results in the map ID record.
Each row names an upstream theorem and a downstream theorem. Search only
compiled bodies, including private helpers, and require a nonempty path.
Audit the logical axioms used by each endpoint and by the other
theorems in the modules proving these links. This includes the
Einstein-frame calculation of the scalar-curvature coupling.

The checks apply to the statements in the imported modules. In particular
the family calculation uses the A19 scan and two polarization probes.
The earlier intensity and regulated Ward arguments are also checked. The exchange argument
uses positive two-point spectral data and the action analysis specifies
the field content, derivative order and allowed contractions.
-/
open Lean Elab Command FromAxioms

run_cmd do
  let checks : Array (String × Name × Name) := #[
    ("charge-conservation>regulated-anomaly-tests",
      ``HigherSpin.spin_one_charge_conservation, ``RegulatedWard.test_iff),
    ("charge-lie-algebra>regulated-anomaly-tests",
      ``Links.definite_charge_commutator, ``NeutralSpectrum.full),
    ("universal-gravitational-coupling>regulated-anomaly-tests",
      ``HigherSpin.spin_two_equivalence_principle, ``UniversalWard.four_iff),
    ("gauge-anomaly-cancellation>charge-quantization-from-anomalies",
      ``TorusReadings.cancellation, ``TorusReadings.measured_charges),
    ("free-spin-statistics>general-spin-statistics",
      ``SpinStatistics.spacelike_can_be_reversed, ``SmearedSpin.covariant_exchange),
    ("charge-quantization-from-anomalies>leading-gravity-matter-action",
      ``Charges.charges_forced, ``MatterVertices.from_tests),
    ("charge-lie-algebra>leading-gravity-matter-action",
      ``Forces.charges_form_lie_algebra, ``GaugeCurvature.quartic),
    ("curved-spacetime-maxwell>leading-gravity-matter-action",
      ``Maxwell.charge_conservation, ``MetricGaugeTerm.equations),
    ("einstein-equation-from-action>leading-gravity-matter-action",
      ``PalatiniVariation.equation, ``GravityDensity.coupled),
    ("general-spin-statistics>leading-gravity-matter-action",
      ``SmearedSpin.covariant_exchange, ``ExchangeVertices.parity),
    ("positive-energy-classification>leading-gravity-matter-action",
      ``AllParticles.all_particles, ``LeadingOperators.nondifferentiated),
    ("quantum-electrodynamics>leading-gravity-matter-action",
      ``QEDGauge.maxwell_dirac_gauge, ``DiracVariation.gauge),
    ("leading-gravity-matter-action>collider-gravity-bound",
      ``CoupledAction.combine, ``HeavySector.collider)]
  let env ← getEnv
  let audit := fun (target : Name) => do
    unless (env.find? target).any (·.isTheorem) do throwError "Expected a theorem at {target}"
    for a in ← collectAxioms target do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwError "Unexpected axiom {a} in {target}"
  let mut subjects : NameSet := {}
  for t in [``ChiralAlgebra.from_absorption, ``EinsteinFrame.leading] do
    subjects := subjects.insert t.getPrefix
    audit t
  -- Keep checking the original alternative after changing the map's main proof.
  let ward := ("regulated Ward argument", ``UniversalWard.four_iff, ``ChargeTests.quantization)
  let intensities := ("given intensity comparisons", ``FamilyReadings.measured_cancellation,
    ``FamilyReadings.measured_charges)
  for (label, source, target) in (checks.push ward).push intensities do
    subjects := subjects.insert target.getPrefix
    audit source
    audit target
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
  IO.println s!"Verified {checks.size} map dependencies and both earlier charge arguments"
  let mut count := 0
  for (n, info) in env.constants do
    if info.isTheorem && subjects.contains (privateToUserName n).getPrefix then
      audit n
      count := count + 1
  IO.println s!"Verified logical axioms of {count} theorems including private helpers"
