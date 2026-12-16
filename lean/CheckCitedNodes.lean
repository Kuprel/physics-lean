import FromAxioms.PolarizationRates
import FromAxioms.ObserverSpectrum
import FromAxioms.ActionSeries

/-!
# Checks for the three former citations in Status order

Run in the Lean directory.

```sh
lake build FromAxioms.PolarizationRates FromAxioms.ObserverSpectrum FromAxioms.ActionSeries
lake env lean CheckCitedNodes.lean
```

These are mathematical theorems with physical hypotheses. For the
minimal family two flat probes suffice, using either local flux
balance or intensity comparisons across polarization settings. The
general multiplet case uses two different chiral indices. Its tests
can use the invariant measure or the heat-regulated intensities.

The spin proof can now take no signalling in a two-copy lab, translations
and an energy floor for filtered states in every frame. It still needs
the fields, local access to their paired products, cyclic vacuum, packet
representation, component transformation laws and separated tests.

The leading-action estimate covers absolutely convergent local expansions
with the stated field content, symmetries and conjugation rules. The two
gradings count engineering dimension and derivatives. The metric change
and surface identities state the additional hypotheses they require.

Check the actual conclusions as well as the terms compiled by Lean.
-/

open FromAxioms

section Anomaly
open ChiralRegulator ChiralMeasure Charges

example (R : Regulator) (B C : Background) (l : List Kind) (hl : AnomalyTraces.Allowed l)
    (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C) (h : consistent R B C l) :
    strongSum l = 0 ∧ weakSum l = 0 ∧ gravitySum l = 0 ∧ cubicSum l = 0 :=
  gauge_anomaly_cancellation R B C l hl hi h

example {m : ℕ} (hm : 0 < m) (q r : ℝ) :
    (FluxPump.admits (ChargeTests.copies m (family q r)) 0 0 ∧
      FluxPump.admits (ChargeTests.copies m (family q r)) 0 1) ↔ q = 2/3 ∧ r = -1 :=
  FluxPump.family_iff hm q r

example {m : ℕ} (hm : 0 < m) (q r : ℝ) (A B : PolarizationRates.ArrayProbe)
    (h₀ : PolarizationRates.unchanged A (ChargeTests.copies m (family q r)) 0)
    (h₁ : PolarizationRates.unchanged B (ChargeTests.copies m (family q r)) 1) :
    (strongSum (family q r) = 0 ∧ weakSum (family q r) = 0 ∧
      gravitySum (family q r) = 0 ∧ cubicSum (family q r) = 0) ∧ q = 2/3 ∧ r = -1 :=
  PolarizationRates.charges A B hm h₀ h₁

end Anomaly

section Statistics
open InteractingStatistics SpectralFields

example {ι F H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup F] [Module ℂ F] {n : ℕ} (φ : InteractingStatistics.Field ι F H n) (L : LinearTests φ)
    (ha : ∀ i, φ.adj (φ.adj i) = i)
    (hu : ∀ i, φ.up (φ.adj i) = φ.up i) (hd : ∀ i, φ.down (φ.adj i) = φ.down i)
    (active : ∃ i v, φ.X i v ≠ 0 ∧ Nonempty (SpacetimeFields.Tests φ i))
    (locality : ∃ z, localAt φ.X φ.sep z) (i j : ι) (f g : F) (sep : φ.sep f g) :
    (Even n → φ.X i f * φ.X j g = φ.X j g * φ.X i f) ∧
    (Odd n → φ.X i f * φ.X j g = -(φ.X j g * φ.X i f)) :=
  SpacetimeFields.general_spin_statistics φ L ha hu hd active locality i j f g sep

open ObserverSpectrum

example {ι F H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup F] [Module ℂ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (M : Multiplet ι F H E n) (D : LocalPairs.Lab (field M))
    (T : LocalPairs.Translations (field M)) (s2 : LocalPairs.causal (field M) D)
    (ha : ∀ i, M.adj (M.adj i) = i)
    (hu : ∀ i, M.up (M.adj i) = M.up i) (hd : ∀ i, M.down (M.adj i) = M.down i)
    (active : ∃ i v, M.X i v ≠ 0 ∧ Nonempty (SpacetimeFields.Tests (field M) i))
    (i j : ι) (f g : F) (sep : M.sep f g) :
    (Even n → M.X i f * M.X j g = M.X j g * M.X i f) ∧
    (Odd n → M.X i f * M.X j g = -(M.X j g * M.X i f)) :=
  ObserverSpectrum.general_spin_statistics M D T s2 ha hu hd active i j f g sep

end Statistics

section Action
open ActionBasis Charges ChiralRegulator

example {M : Type*} [AddCommGroup M] [Module ℂ M] {A : Type*} [AddCommGroup A]
    [StarAddMonoid A] {n : ℕ} {q r : ℝ} (P : Word →₀ M)
    {R : ChiralMeasure.Regulator} {B C : Background} (hn : 0 < n)
    (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C)
    (h : ChiralMeasure.consistent R B C (ChargeTests.copies n (family q r)))
    (eval : Word → M → A) (zero : ∀ w, eval w 0 = 0)
    (real : ∀ w ∈ yukawa, eval (bar w) (P (bar w)) = star (eval w (P w)))
    (allowed : ActionCovariance.tests P q r) :
    P.support ⊆ basis ∧ P.sum eval =
      sector P eval gravity + sector P eval gauge + sector P eval matter +
       (sector P eval scalar + sector P eval potential) +
       (LeadingAction.masses P eval + star (LeadingAction.masses P eval)) := by
  have result := ActionCovariance.leading_gravity_matter_action P hn hi h eval zero real
  exact ⟨result.1.mp allowed,result.2 allowed⟩

open ActionSeries

example {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ} {q r : ℝ} (P : Word → M)
    (hn : 0 < n) (A B : PolarizationRates.ArrayProbe)
    (h₀ : PolarizationRates.unchanged A (ChargeTests.copies n (family q r)) 0)
    (h₁ : PolarizationRates.unchanged B (ChargeTests.copies n (family q r)) 1)
    (symm : ActionSeries.symmetric P q r) (eval : Word → M → ℂ)
    (zero : ∀ w, eval w 0 = 0)
    (real : ∀ w ∈ yukawa, eval (bar w) (P (bar w)) = star (eval w (P w)))
    (abs : Summable fun w => ‖eval w (P w)‖)
    {t s : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖(∑' w, scaled t s eval w (P w)) - five (retained P) (scaled t s eval)‖ ≤
      (t^5 + s^3) * ∑' w, ‖eval w (P w)‖ := by
  have h := PolarizationRates.charges A B hn h₀ h₁
  obtain ⟨g₀,g₁⟩ := (FluxPump.family_iff hn q r).mpr h.2
  exact (ActionSeries.leading_gravity_matter_action P hn g₀ g₁ symm eval zero real abs).2 t ht s hs

end Action

open Lean Elab Command

run_cmd do
  let rows : Array (String × Name × Array Name) := #[
    ("gauge-anomaly-cancellation", ``ChiralMeasure.gauge_anomaly_cancellation,
      #[``ChiralMeasure.volume, ``ChiralMeasure.degeneracy, ``ChiralMeasure.invariant_iff,
        ``AnomalyTraces.cancel_iff]),
    ("gauge-anomaly-cancellation", ``MeasureWard.current_from_measure,
      #[``ChiralMeasure.character, ``RegulatedWard.current_limit]),
    ("gauge-anomaly-cancellation", ``MeasureWard.polarization,
      #[``ChiralMeasure.criterion, ``RegulatedWard.test, ``WardTraces.universal]),
    ("gauge-anomaly-cancellation", ``FluxPump.family_iff,
      #[``FluxPump.gauge_anomaly_cancellation, ``FluxPump.necessary, ``FluxPump.closed,
        ``FluxPump.net, ``FluxPump.total, ``FluxPump.count, ``FluxPump.difference,
        ``TorusIndex.index_eq, ``TorusIndex.dimension, ``TorusIndex.kernel,
        ``TorusIndex.differential, ``TorusIndex.opposite, ``FluxPump.realizable,
        ``FluxPump.route, ``Charges.charges_forced]),
    ("gauge-anomaly-cancellation", ``FluxPump.all_tests,
      #[``FluxPump.family_iff, ``RegulatedWard.test_iff, ``WardTraces.universal]),
    ("gauge-anomaly-cancellation", ``PolarizationRates.gauge_anomaly_cancellation,
      #[``PolarizationRates.test_iff, ``PolarizationRates.zero_iff, ``PolarizationRates.difference,
        ``PolarizationRates.shifted, ``RegulatedWard.current_limit, ``RegulatedWard.conservation,
        ``HigherSpin.spin_one_charge_conservation, ``UniversalWard.four_iff]),
    ("gauge-anomaly-cancellation", ``PolarizationRates.charges,
      #[``PolarizationRates.measured, ``PolarizationRates.family_iff, ``PolarizationRates.isolate,
        ``PolarizationRates.flat_iff, ``PolarizationRates.zero_iff, ``PolarizationRates.difference,
        ``PolarizationRates.limit, ``FluxPump.net, ``TorusIndex.index_eq, ``Charges.charges_forced]),
    ("general-spin-statistics", ``SpectralFields.every_pair,
      #[``SpectralFields.general_spin_statistics, ``SpectralFields.polarization,
        ``InteractingStatistics.separating, ``LorentzSpectrum.covariance,
        ``SpacelikeSmearing.rapid, ``SpacelikeSmearing.interchange,
        ``SpectralBoost.complex_boost, ``SpacelikeBoundary.positive]),
    ("general-spin-statistics", ``SpacetimeFields.general_spin_statistics,
      #[``SpacetimeFields.narrow, ``SpacetimeFields.limit, ``SpectralFields.polarization,
        ``InteractingStatistics.signal, ``SpacelikeBoundary.exchange]),
    ("general-spin-statistics", ``ObserverSpectrum.general_spin_statistics,
      #[``ObserverSpectrum.support, ``ObserverSpectrum.window, ``ObserverSpectrum.cone,
        ``ObserverSpectrum.covariance, ``LocalPairs.general_spin_statistics,
        ``LocalPairs.move_pair, ``LocalPairs.exchange, ``LocalPairs.doubled,
        ``LocalPairs.remote, ``LocalPairs.extend, ``PremiseLinks.commute_of_noSignal,
        ``SpacetimeFields.general_spin_statistics, ``SpacelikeBoundary.positive]),
    ("leading-gravity-matter-action", ``ActionSeries.in_every_gauge,
      #[``ConnectionJets.factor, ``ConnectionJets.invariant, ``ConnectionJets.normal,
        ``ConnectionJets.all_curvatures, ``ActionSeries.leading_gravity_matter_action,
        ``ActionSeries.decomposition, ``ActionSeries.tailBound, ``ActionSeries.small,
        ``ActionSeries.selection, ``ActionSeries.first_order, ``ActionSeries.integer_dimension,
        ``ActionCovariance.parity, ``ActionCovariance.alternating, ``ActionBasis.classification,
        ``FluxPump.gauge_anomaly_cancellation, ``ActionBasis.decompose, ``LeadingAction.three]),
    ("leading-gravity-matter-action", ``ActionCovariance.leading_gravity_matter_action,
      #[``ActionCovariance.parity, ``ActionCovariance.alternating, ``ActionBasis.classification,
        ``ChiralMeasure.gauge_anomaly_cancellation, ``MatterVertices.pairs, ``ActionBasis.decompose]),
    ("leading-gravity-matter-action", ``LeadingAction.gauge_form,
      #[``InternalContractions.adjoint, ``InternalContractions.no_mixing]),
    ("leading-gravity-matter-action", ``LeadingAction.fermion,
      #[``InternalContractions.fundamental, ``SpinorContractions.kinetic_iff]),
    ("leading-gravity-matter-action", ``LeadingAction.yukawa_form,
      #[``InternalContractions.fundamental, ``SpinorContractions.weak_iff]),
    ("leading-gravity-matter-action", ``LeadingAction.bosonic,
      #[``GravityDensity.reduce, ``MetricGaugeTerm.reduce, ``ActionBoundary.second_order]),
    ("leading-gravity-matter-action", ``EinsteinFrame.parameters, #[``CurvedDoublet.classify]),
    ("leading-gravity-matter-action", ``EinsteinFrame.leading, #[``EinsteinFrame.transform])]
  let env ← getEnv
  let audit := fun (n : Name) => do
    unless (env.find? n).any (·.isTheorem) do throwError "Expected a theorem at {n}"
    for a in ← collectAxioms n do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwError "Unexpected axiom {a} in {n}"
  let mut total := 0
  for (id, target, sources) in rows do
    audit target
    let mut todo := #[target]
    let mut seen : NameSet := {}
    let mut i := 0
    while i < todo.size && !sources.all (fun s => seen.contains s) do
      let n := todo[i]!
      i := i + 1
      if seen.contains n then continue
      seen := seen.insert n
      let some info := env.find? n | continue
      let some body := info.value? (allowOpaque := true) | continue
      for dep in body.getUsedConstants do
        if (`FromAxioms).isPrefixOf (privateToUserName dep) then todo := todo.push dep
    for source in sources do
      unless seen.contains source do throwError "Missing proof dependency {target} on {source}"
      total := total + 1
    IO.println s!"{id}  {target}  ({sources.size} checked dependencies)"
  let modules : Array Name := #[
    `FromAxioms.ChiralMeasure, `FromAxioms.MeasureWard,
    `FromAxioms.TorusIndex, `FromAxioms.FluxPump, `FromAxioms.PolarizationRates,
    `FromAxioms.LorentzSpectrum, `FromAxioms.InteractingStatistics,
    `FromAxioms.SpacelikeSmearing, `FromAxioms.SpacelikeBoundary, `FromAxioms.SpectralFields,
    `FromAxioms.SpacetimeFields, `FromAxioms.LocalPairs, `FromAxioms.ObserverSpectrum,
    `FromAxioms.ActionBasis, `FromAxioms.SpinorContractions,
    `FromAxioms.InternalContractions,
    `FromAxioms.ActionBoundary, `FromAxioms.LeadingAction, `FromAxioms.ActionCovariance,
    `FromAxioms.ConnectionJets, `FromAxioms.ActionSeries]
  let mut count := 0
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "Module not loaded {mod}"
    let before := count
    for info in env.header.moduleData[idx.toNat]!.constants do
      if info.isTheorem then
        audit info.name
        count := count + 1
    unless before < count do throwError "No theorems audited in {mod}"
  IO.println s!"Verified {total} dependencies and audited {count} theorems in {modules.size} modules"
