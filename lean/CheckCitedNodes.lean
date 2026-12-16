import FromAxioms.SourceLaboratory
import FromAxioms.ObserverAction
import FromAxioms.AxiomExperiments
import FromAxioms.MixedVacuum
import FromAxioms.ExperimentLimits
import FromAxioms.RoughSpectrum
import FromAxioms.FiniteHistoryTests
import FromAxioms.ObservedTests
import FromAxioms.LaboratoryCluster
import FromAxioms.VacuumCurvature
import FromAxioms.PolarizationRates
import FromAxioms.ObserverSpectrum
import FromAxioms.ActionSeries

/-!
# Checks for the three former citations in Status order

Run in the Lean directory.

```sh
lake build FromAxioms.SourceLaboratory FromAxioms.RoughSpectrum FromAxioms.ObserverAction FromAxioms.MixedVacuum FromAxioms.ExperimentLimits
lake env lean CheckCitedNodes.lean
```

SourceLaboratory.from_sources derives the needed compact control group
and level faces, reconstructs the laboratories and uses the same bit
in all three predictions. Its statement retains the readout, closure,
calibration, sector, pair, register, history and field hypotheses.

The common detector starts at the revised reconstruction rules,
including its subspace and laboratory composition hypotheses. Both tests
use one effect. MatrixReconstruction supplies a concrete instance.
The general results use Model and Rules for the finite laboratories.

* Charge. Reconstruct one binary detector. Integrate straight currents
  and compare probabilities under frame changes fixing a light ray.
  The two crossing experiments and the particle family specify the
  physical model. Only the soft limits at three settings must agree.
  Different matter lists can give identical signals in every cell.
* Statistics. Reconstruct operators on the common domain of histories.
  For linear combinations of isometries one jointly approximable state
  always exists. For composing translations with stationary limiting
  averages, real overlaps continuous at zero determine the time group.
  Tests over shrinking intervals characterize generator positivity. They supply the
  history spectra without assuming a first energy moment. RoughSpectrum
  gives an example that has no representation with such a moment.
  The finite tests use a common time resolution and allow errors
  tending to zero.
  Calibrated scans and a first-order intensity comparison at rest give
  the single-component measure and its finite-boost scaling. The local
  controls, labels and spacelike test are constructed for a scalar
  zero mode. Their availability in a general field remains an input.
* Action. Use the second variation of a smooth finite-dimensional energy
  at its minimum with the standard kinetic term. Identify exactly which
  sources have a static pole. Bound the response after removing the pole.
  For the massive modes derive convergence and the leading estimate from
  finitely many symmetric source vertices, the Hermitian readout and the
  two charge probes. Continuous gapped operators need no dimension bound.
  For a normalized quadratic symbol, frame invariance on a continuous family of
  Lorentz boosts gives the field equation at every momentum in range.
  In the spin-two current model one long-range source and frame tests on
  connected collisions give universal coupling of the pole to energy.
  The general series theorem assumes convergence.

AxiomExperiments.from_axioms uses the original laboratory hypotheses
and one binary effect throughout. The field and experimental inputs are
conditional. ExperimentLimits checks specific failures of stronger claims.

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
    ("gauge-anomaly-cancellation", ``SourceLaboratory.from_sources,
      #[``ControlImage.compact, ``ControlImage.paths, ``ControlImage.pair,
        ``Reconstruction.preparations, ``Reconstruction.exact_of_limits,
        ``SingleLevel.certain, ``SingleLevel.normalized, ``WeightedFaces.adjacent,
        ``WeightedFaces.transfer, ``TestExtension.reconstruct, ``SharedSources.predictions,
        ``SharedSources.calibrated, ``BitProtocols.contrast, ``BitProtocols.equal_rates,
        ``BitProtocols.gauge_anomaly_cancellation, ``FluxPump.family_iff]),
    ("general-spin-statistics", ``SourceLaboratory.from_sources,
      #[``SourceStatistics.from_order, ``OrderSpeed.finite_speed, ``OrderSpeed.reversed,
        ``CausalPulses.undisturbed, ``HistoryOrbits.directions, ``HistoryOrbits.time_integral,
        ``BoostedEnergy.positive, ``BoostedEnergy.dark_windows, ``HistoryEnergy.general_spin_statistics]),
    ("leading-gravity-matter-action", ``SourceLaboratory.from_sources,
      #[``SourceAction.leading_gravity_matter_action, ``BoostedEnergy.ground,
        ``SourceAction.total_energy, ``BitProtocols.equal_couplings, ``NeutralTail.observed_pair,
        ``NeutralTail.no_growth, ``RadialDecay.isolate, ``RadialModes.solution,
        ``SourceAction.symbol_invariant, ``SourceAction.expansion, ``ObserverAction.transfer,
        ``MassiveExpansion.effective_of_flux]),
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
    ("gauge-anomaly-cancellation", ``FrameDetector.from_laboratories,
      #[``TransitionMeter.exists_meter, ``TransitionMeter.normalized, ``TransitionMeter.reading,
        ``TransitionMeter.same, ``QuantumConsequences.projection_reading,
        ``QuantumConsequences.coordinates, ``TestExtension.reconstruct, ``FrameDetector.single,
        ``FrameDetector.parallel_iff, ``FrameDetector.conservation, ``FrameDetector.intensities,
        ``FrameDetector.family_test, ``FrameDetector.gauss, ``RayEmission.factor,
        ``RayEmission.residue, ``RayEmission.transform, ``RayEmission.allowed,
        ``Gauge.shifted_frame_eq_shifted_pol, ``PolarizationRates.difference, ``FluxPump.route,
        ``FluxPump.family_iff, ``TorusIndex.index_eq]),
    ("gauge-anomaly-cancellation", ``ObservedTests.concrete,
      #[``ObservedTests.from_axioms, ``ObservedTests.both, ``ObservedTests.calibration,
        ``ObservedTests.same_effect, ``Laboratory.positive, ``Laboratory.unique,
        ``ChartDevices.extend, ``ChartDevices.paths, ``ChartDevices.wiring,
        ``MatrixReconstruction.subspace, ``MatrixLabs.all_bit_tests,
        ``TestExtension.reconstruct, ``QuantumConsequences.projection_reading,
        ``TransitionMeter.reading, ``FrameDetector.family_test, ``FrameDetector.single,
        ``LabInterference.no_signal, ``LabInterference.density]),
    ("gauge-anomaly-cancellation", ``SoftDetector.gauge_anomaly_cancellation,
      #[``SoftDetector.compatible, ``SoftDetector.iff_zero, ``SoftDetector.sampled,
        ``SoftDetector.compare, ``SoftDetector.probability_limit, ``SoftDetector.amplitude,
        ``RayEmission.factor, ``FrameDetector.family_test, ``FluxPump.family_iff]),
    ("gauge-anomaly-cancellation", ``SoftDetector.strict,
      #[``SoftDetector.iff_zero, ``RayEmission.allowed, ``TransitionMeter.same]),
    ("gauge-anomaly-cancellation", ``ProbeModels.concrete,
      #[``ProbeModels.construct, ``ProbeModels.all_beams, ``FluxPump.realizable, ``FluxPump.net,
        ``ProbeModels.alternatives, ``ProbeModels.unchanged, ``ProbeModels.cell,
        ``ProbeModels.distinct, ``ProbeModels.fails, ``ObservedTests.concrete]),
    ("gauge-anomaly-cancellation", ``ProbeModels.identical,
      #[``ProbeModels.cell]),
    ("gauge-anomaly-cancellation", ``AxiomExperiments.from_axioms,
      #[``AxiomExperiments.from_rules, ``AxiomExperiments.with_port, ``AxiomExperiments.anomaly,
        ``ObservedTests.same_effect, ``ObservedTests.calibration,
        ``SoftDetector.gauge_anomaly_cancellation, ``ProbeModels.construct,
        ``Laboratory.positive, ``Laboratory.unique,
        ``QuantumConsequences.projection_reading, ``TestExtension.reconstruct]),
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
    ("general-spin-statistics", ``HistoryStatistics.general_spin_statistics,
      #[``LaboratoryLimit.physical, ``LaboratoryLimit.conjugate, ``LaboratoryLimit.nonnegative,
        ``LaboratoryLimit.moments, ``LaboratoryLimit.State.well_defined,
        ``LaboratoryLimit.State.adjoint, ``LaboratoryLimit.State.create,
        ``HistoryStatistics.energy_floor, ``HistoryStatistics.translates,
        ``HistoryStatistics.exchange, ``LocalVacuum.cyclicity, ``LocalVacuum.access,
        ``LocalVacuum.rectangle, ``LocalVacuum.isometry, ``LocalVacuum.covariance,
        ``SpectralUniqueness.unique, ``SpectralUniqueness.differentiable,
        ``SpectralUniqueness.slope_bound, ``LabInterference.exists_port,
        ``LabInterference.no_signal, ``LabInterference.coherence, ``LabInterference.density,
        ``LabInterference.frequency, ``PulseStatistics.general_spin_statistics,
        ``PulseStatistics.causal_lab, ``PulseStatistics.recover, ``PulseStatistics.derivative,
        ``ObserverSpectrum.general_spin_statistics, ``SpacetimeFields.general_spin_statistics,
        ``TestExtension.reconstruct]),
    ("general-spin-statistics", ``LaboratoryCluster.general_spin_statistics,
      #[``LaboratoryCluster.unit_bound, ``LaboratoryCluster.bounded,
        ``LaboratoryCluster.accumulation, ``LaboratoryCluster.cluster,
        ``LaboratoryCluster.finite_state, ``LaboratoryCluster.experiments,
        ``LaboratoryCluster.stationary, ``LaboratoryLimit.State.unit_norm,
        ``LaboratoryLimit.State.expectation, ``LaboratoryLimit.physical,
        ``QuantumConsequences.coordinates, ``HistoryStatistics.energy_floor,
        ``HistoryStatistics.exchange, ``LocalVacuum.cyclicity, ``SpectralUniqueness.unique,
        ``LabInterference.no_signal, ``PulseStatistics.recover]),
    ("general-spin-statistics", ``RoughSpectrum.strict_extension,
      #[``RoughSpectrum.no_finite_moment, ``RoughSpectrum.rough, ``RoughSpectrum.slope,
        ``RoughSpectrum.difference, ``RoughSpectrum.initial, ``SpectralUniqueness.unique,
        ``SpectralUniqueness.smooth_moment, ``SpectralUniqueness.boundary_unique]),
    ("general-spin-statistics", ``FiniteHistoryTests.general_spin_statistics,
      #[``FiniteHistoryTests.joint_samples, ``FiniteHistoryTests.on_compact,
        ``FiniteHistoryTests.continuous, ``FiniteHistoryTests.transfer, ``FiniteHistoryTests.tests,
        ``HistoryEnergy.general_spin_statistics, ``HistoryEnergy.diagonal,
        ``HistoryEnergy.spectra, ``HistoryEnergy.stability, ``HistoryEnergy.measured,
        ``HistoryEnergy.support, ``HistoryEnergy.fourier, ``HistoryEnergy.positive,
        ``IntervalEnergy.iff_floor, ``IntervalEnergy.recover, ``IntervalEnergy.identity,
        ``IntervalEnergy.estimate, ``IntervalEnergy.small, ``Stone.at_zero,
        ``Stone.self_adjoint, ``SpectralEnergy.halfspace, ``SpectralEnergy.test_nonneg,
        ``JointMomentum.characteristic, ``HistoryMotion.reconstruction,
        ``HistoryMotion.motion, ``HistoryMotion.strong, ``GramCompletion.extend,
        ``HistorySpectrum.general_spin_statistics, ``HistorySpectrum.windows,
        ``HistorySpectrum.mixed, ``HistorySpectrum.orbit, ``HistorySpectrum.difference,
        ``CyclicIsometry.extension, ``SpectralCharacters.total,
        ``LaboratoryCluster.general_spin_statistics, ``LaboratoryCluster.stationary,
        ``LaboratoryCluster.experiments, ``LocalVacuum.cyclicity,
        ``SpectralUniqueness.unique, ``SpectralUniqueness.smooth_moment,
        ``SpectralUniqueness.primitive_derivative, ``SpectralUniqueness.boundary_unique,
        ``HistoryStatistics.exchange, ``LabInterference.no_signal,
        ``PulseStatistics.recover, ``TestExtension.reconstruct]),
    ("general-spin-statistics", ``WindowTests.general_spin_statistics,
      #[``WindowTests.simultaneous, ``WindowTests.convergence, ``WindowTests.local_response,
        ``WindowTests.no_counts, ``WindowTests.tempered, ``WindowTests.moment,
        ``WindowLimits.recover, ``WindowLimits.bounded, ``WindowLimits.growth_of_scan,
        ``WindowBoost.covariance, ``WindowBoost.read, ``WindowBoost.integrate, ``WindowBoost.scale,
        ``WindowBoost.propagate, ``WindowBoost.compose, ``WindowBoost.floor,
        ``WindowBoost.intensity, ``FiniteHistoryTests.general_spin_statistics,
        ``HistoryStatistics.exchange]),
    ("general-spin-statistics", ``ScalarControls.concrete,
      #[``ScalarControls.from_rules, ``ScalarControls.matrixRules, ``ScalarControls.no_signal,
        ``ScalarControls.independent, ``ScalarControls.invariant, ``ScalarControls.generate,
        ``ScalarControls.apply_turn, ``ScalarControls.two, ``ScalarControls.insertion,
        ``ScalarLaboratory.samples, ``ScalarLaboratory.exact_average, ``ScalarLaboratory.energy,
        ``ScalarLaboratory.near, ``ScalarLaboratory.dark, ``ScalarLaboratory.tail,
        ``ScalarLaboratory.cutoff, ``ScalarLaboratory.compare, ``ScalarLaboratory.active,
        ``ScalarLaboratory.separated, ``SpacelikeWindow.regular, ``SpacelikeWindow.parts,
        ``SpacelikeWindow.nonzero, ``WindowTests.general_spin_statistics,
        ``PulseStatistics.recover, ``LabInterference.no_signal]),
    ("general-spin-statistics", ``ExperimentLimits.energy_and_calibration,
      #[``ExperimentLimits.weight, ``ScalarLaboratory.compare, ``ScalarLaboratory.near]),
    ("general-spin-statistics", ``ExperimentLimits.restricted_controls,
      #[``ScalarControls.independent]),
    ("general-spin-statistics", ``AxiomExperiments.from_axioms,
      #[``WindowTests.general_spin_statistics, ``FiniteHistoryTests.tests,
        ``HistoryStatistics.exchange, ``PulseStatistics.recover, ``LabInterference.no_signal,
        ``TestExtension.reconstruct]),
    ("general-spin-statistics", ``AxiomExperiments.concrete,
      #[``ScalarControls.concrete, ``AxiomExperiments.with_port, ``ObservedTests.same_effect,
        ``MatrixReconstruction.subspace, ``ChartDevices.wiring]),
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
    ("leading-gravity-matter-action", ``MassiveExpansion.leading_gravity_matter_action,
      #[``FiniteGap.zero_cost, ``FiniteGap.strict, ``FiniteGap.compact_gap,
        ``FiniteGap.Gap.estimate, ``FiniteGap.Gap.solve, ``FiniteGap.Gap.contraction,
        ``FiniteGap.Gap.decay, ``FiniteGap.Gap.converges, ``FiniteGap.Gap.recursion,
        ``FiniteGap.Gap.equation, ``FiniteGap.Gap.unique, ``FiniteGap.Gap.eliminate,
        ``MassiveExpansion.effective, ``MassiveExpansion.grade, ``MassiveExpansion.regroup,
        ``MassiveExpansion.grouped, ``MassiveExpansion.summable, ``MassiveExpansion.absolute,
        ``MassiveExpansion.expanded, ``MassiveExpansion.allowed_descendant,
        ``MassiveExpansion.allowed_bar, ``MassiveExpansion.invariant, ``MassiveExpansion.conjugate,
        ``MassiveExpansion.integrable_action, ``MassiveExpansion.exact_action,
        ``ActionSeries.leading_gravity_matter_action, ``ActionSeries.selection,
        ``ActionSeries.tailBound, ``ActionSeries.decomposition, ``FrameDetector.gauss,
        ``FrameDetector.conservation, ``FluxPump.gauge_anomaly_cancellation]),
    ("leading-gravity-matter-action", ``VacuumCurvature.leading_gravity_matter_action,
      #[``VacuumCurvature.curvature, ``VacuumCurvature.pair, ``VacuumCurvature.stable,
        ``VacuumCurvature.static, ``VacuumCurvature.bounded, ``VacuumCurvature.coupling,
        ``VacuumCurvature.kernel, ``VacuumCurvature.remainder, ``VacuumCurvature.estimate,
        ``VacuumCurvature.range_iff, ``VacuumCurvature.response, ``FiniteGap.compact_gap,
        ``FrameDetector.from_laboratories, ``TestExtension.reconstruct,
        ``MassiveExpansion.leading_gravity_matter_action, ``ActionSeries.tailBound]),
    ("leading-gravity-matter-action", ``FiniteGap.Gap.solve,
      #[``FiniteGap.Gap.represents, ``FiniteGap.Gap.coercive]),
    ("leading-gravity-matter-action", ``FieldRealization.concrete,
      #[``FieldRealization.leading_gravity_matter_action, ``FieldRealization.smooth,
        ``FieldRealization.ground, ``FieldRealization.equation_iff, ``FieldRealization.second,
        ``FieldRealization.symmetries, ``FieldRealization.elimination, ``FieldRealization.signal,
        ``KineticFrame.compatible, ``KineticFrame.forced, ``KineticFrame.split,
        ``MassiveExpansion.effective, ``FiniteGap.Gap.eliminate, ``ActionSeries.tailBound]),
    ("leading-gravity-matter-action", ``MixedVacuum.leading_gravity_matter_action,
      #[``MixedVacuum.long_range, ``MixedVacuum.light_kernel, ``MixedVacuum.heavy_mode,
        ``MixedVacuum.hessian, ``MixedVacuum.solve, ``MixedVacuum.active, ``MixedVacuum.stability,
        ``MixedVacuum.smooth, ``MixedVacuum.minimum, ``FieldRealization.symmetries,
        ``VacuumCurvature.response, ``MassiveExpansion.leading_gravity_matter_action]),
    ("leading-gravity-matter-action", ``EnergyCoupling.coupling,
      #[``EnergyCoupling.connected, ``EnergyCoupling.equality, ``EnergyCoupling.single,
        ``EnergyCoupling.measured, ``EnergyCoupling.static_limit, ``EnergyCoupling.solves,
        ``EnergyCoupling.scale, ``SpinTwoDetector.universal, ``SpinTwoDetector.limit,
        ``SpinTwoDetector.amplitude, ``SpinTwoDetector.linear, ``HigherSpin.collision_sum,
        ``RayEmission.factor, ``RayEmission.allowed, ``VacuumCurvature.range_iff,
        ``VacuumCurvature.estimate]),
    ("leading-gravity-matter-action", ``AxiomExperiments.from_axioms,
      #[``AxiomExperiments.with_port, ``AxiomExperiments.action, ``EnergyCoupling.coupling,
        ``VacuumCurvature.stable, ``VacuumCurvature.response, ``SoftDetector.compatible,
        ``MassiveExpansion.leading_gravity_matter_action, ``TestExtension.reconstruct]),
    ("leading-gravity-matter-action", ``ObserverAction.leading_gravity_matter_action,
      #[``ObserverAction.transfer, ``ObserverAction.identify, ``ObserverAction.momentum,
        ``ObserverAction.iff_normal, ``ObserverAction.recover, ``ObserverAction.frame,
        ``ObserverAction.reverse, ``ObserverAction.preserves, ``KineticFrame.forced,
        ``KineticFrame.split, ``AxiomExperiments.from_rules, ``AxiomExperiments.action,
        ``VacuumCurvature.stable, ``MassiveExpansion.exact_action, ``ActionSeries.tailBound,
        ``TestExtension.reconstruct]),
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
    `FromAxioms.ConnectionJets, `FromAxioms.ActionSeries,
    `FromAxioms.TransitionMeter, `FromAxioms.RayEmission, `FromAxioms.FrameDetector,
    `FromAxioms.LabInterference, `FromAxioms.PulseStatistics, `FromAxioms.LaboratoryLimit,
    `FromAxioms.SpectralUniqueness, `FromAxioms.RoughSpectrum, `FromAxioms.LocalVacuum,
    `FromAxioms.HistoryStatistics, `FromAxioms.LaboratoryCluster,
    `FromAxioms.HistorySpectrum, `FromAxioms.HistoryMotion, `FromAxioms.IntervalEnergy,
    `FromAxioms.HistoryEnergy, `FromAxioms.FiniteHistoryTests,
    `FromAxioms.FiniteGap, `FromAxioms.GapResponse, `FromAxioms.MassiveExpansion,
    `FromAxioms.VacuumCurvature, `FromAxioms.ObservedTests,
    `FromAxioms.SoftDetector, `FromAxioms.ProbeModels, `FromAxioms.WindowBoost,
    `FromAxioms.WindowLimits, `FromAxioms.WindowTests, `FromAxioms.SpacelikeWindow,
    `FromAxioms.ScalarLaboratory, `FromAxioms.ScalarControls, `FromAxioms.KineticFrame,
    `FromAxioms.FieldRealization, `FromAxioms.MixedVacuum, `FromAxioms.ExperimentLimits,
    `FromAxioms.SpinTwoDetector, `FromAxioms.EnergyCoupling, `FromAxioms.AxiomExperiments,
    `FromAxioms.ObserverAction, `FromAxioms.ControlImage, `FromAxioms.SingleLevel,
    `FromAxioms.WeightedFaces, `FromAxioms.BitProtocols, `FromAxioms.BoostedEnergy,
    `FromAxioms.CausalPulses, `FromAxioms.OrderSpeed, `FromAxioms.HistoryOrbits,
    `FromAxioms.SourceStatistics, `FromAxioms.RadialModes, `FromAxioms.RadialDecay,
    `FromAxioms.NeutralTail, `FromAxioms.SourceAction, `FromAxioms.SharedSources,
    `FromAxioms.SourceLaboratory]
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
