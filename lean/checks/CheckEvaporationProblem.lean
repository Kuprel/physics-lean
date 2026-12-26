import math.EvaporationStatement
import math.EvaporationAlarm
import math.EvaporationCountermodel
import math.EvaporationSpectator
import math.EvaporationSource
import math.EvaporationVerdict
import math.EvaporationChannel
import math.EvaporationReference
import math.UnsolvedTargets
import math.AxiomScan

/-!
# Audit of the evaporation question

`evaporationFromCollapse` and `evaporationCounterexample` speak about one
fixed experiment. U22 asks whether some experiment meets the first. These
equivalences reduce the statements to physical and regulated tests.
No realization of either side is claimed.
-/

open Theory
open Filter EvaporationInput EvaporationProblem EvaporationCollapse EvaporationOrder EvaporationTests
open EvaporationAccounting EvaporationApparatus
open scoped Topology

namespace EvaporationProblemChecks

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] {S : Setup H K J}

theorem recovery :
    UnsolvedTargets.evaporationFromCollapse S ↔ Calibrated S ∧ EnergyTight S ∧ PositiveTests S :=
  EvaporationStatement.positive_tests

theorem counterexample :
    UnsolvedTargets.evaporationCounterexample S ↔ Calibrated S ∧ EnergyTight S ∧ NegativeTests S :=
  EvaporationStatement.negative_tests

theorem incompatible (hr : UnsolvedTargets.evaporationFromCollapse S)
    (hf : UnsolvedTargets.evaporationCounterexample S) : False :=
  EvaporationStatement.exclusive hr hf

theorem alternatives : EvaporationStatement.Ready S ↔
    UnsolvedTargets.evaporationFromCollapse S ∨ UnsolvedTargets.evaporationCounterexample S :=
  EvaporationStatement.answers

theorem possible : UnsolvedTargets.evaporationPossible ↔
    ∃ E : Experiment, Calibrated E.setup ∧ EnergyTight E.setup ∧ PositiveTests E.setup := by
  simp only [UnsolvedTargets.evaporationPossible, EvaporationStatement.Possible,
    EvaporationStatement.positive_tests]

theorem forced :
    UnsolvedTargets.evaporationForced ↔
      (∃ E : Experiment, Calibrated E.setup ∧ EnergyTight E.setup ∧ PositiveTests E.setup) ∧
      ¬ ∃ E : Experiment, Calibrated E.setup ∧ EnergyTight E.setup ∧ NegativeTests E.setup :=
  EvaporationStatement.forced_tests

theorem countermodel : UnsolvedTargets.evaporationCountermodel ↔
    ∃ E : Experiment, Calibrated E.setup ∧ EnergyTight E.setup ∧ NegativeTests E.setup := by
  simp only [UnsolvedTargets.evaporationCountermodel, EvaporationStatement.Countermodel,
    EvaporationStatement.negative_tests]

theorem scattering {e : Evidence S} (h : Valid e) (hi : Calibrated S) (hc : EnergyTight S) :
    UnsolvedTargets.evaporationFromCollapse S ↔
      UnsolvedTargets.evaporationScattering S.D.incoming.flow.U S.D.outgoing.flow.U
        (remnant e.order.tail S.D.emission) (kernel e.order.tail S.D.emission) := by
  let _ := h.physical.setup.nontrivial
  have ht : UnsolvedTargets.evaporationFromCollapse S ↔ Unitary S e.order :=
    EvaporationStatement.fixed_positive.trans
      ((and_iff_right (show EvaporationStatement.Ready S from ⟨hi,hc,e,h⟩)).trans h.order.symm)
  exact ht.trans (EvaporationVerdict.endpoint _ _ h.limits.final)

theorem one_mass {e : Evidence S} (h : Valid e) (hi : Calibrated S) (hc : EnergyTight S)
    {a : H} (ha : a ≠ 0) (v : Trial S.F) :
    UnsolvedTargets.evaporationFromCollapse S ↔
      NoRemnant Procedure.cutoffFirst.tail S.D.emission ∧
      QubitWindows Procedure.cutoffFirst.tail S.D.emission e.basis a ∧
      Tendsto (e.calibration.scene v).mass atTop (𝓝 0) := by
  rw [UnsolvedTargets.evaporationFromCollapse,EvaporationStatement.fixed_positive,
    and_iff_right (show EvaporationStatement.Ready S from ⟨hi,hc,e,h⟩),← h.order]
  exact EvaporationOffset.one_mass h hc ha v

/-- For a calibrated scalar source the visibility premise is a
consequence of single-displacement measurements on translated trials. -/
theorem scalar_source {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {B : EvaporationSource.Laboratory S.F E X} (hm : B.Matches)
    (hs : EvaporationApparatus.Symmetric S.O) (hl : Local S) (hq : Quiet S)
    {e : Evidence S} (h : Valid e) (hc : EnergyTight S) {a : H} (ha : a ≠ 0) (v : Trial S.F) :
    UnsolvedTargets.evaporationFromCollapse S ↔
      NoRemnant Procedure.cutoffFirst.tail S.D.emission ∧
      QubitWindows Procedure.cutoffFirst.tail S.D.emission e.basis a ∧
      Tendsto (e.calibration.scene v).mass atTop (𝓝 0) :=
  one_mass h ⟨sourced hm,hs,hl,hq⟩ hc ha v

theorem different_masses {e : Evidence S} (h : Valid e) (hi : Calibrated S) (hc : EnergyTight S)
    {a : H} (ha : a ≠ 0) {v w : Trial S.F} {m n : ℝ}
    (hv : Tendsto (e.calibration.scene v).mass atTop (𝓝 m))
    (hw : Tendsto (e.calibration.scene w).mass atTop (𝓝 n)) (hm : m ≠ n) :
    UnsolvedTargets.evaporationCounterexample S ∧
    EvaporationDeficit.Shortfall e.basis Procedure.cutoffFirst.tail S.D.emission a := by
  have hf := EvaporationOffset.mass_difference h hc hv hw hm ha
  exact ⟨(EvaporationStatement.specified h hi hc).2.mpr
    ((EvaporationOffset.negative h hc ha v).mpr (.inr (.inl hf))),hf⟩

/-- Either verdict must prove both energy limits on every input in
the incoming domain. The output state can be mixed. -/
theorem energy_ledger
    (h : UnsolvedTargets.evaporationFromCollapse S ∨ UnsolvedTargets.evaporationCounterexample S)
    {ψ : H} (hd : ψ ∈ S.D.incoming.frequency.domain) :
    (∀ t : ℝ, 0 ≤ t → Ledger S atTop (fun n => (n,t)) ψ) ∧
      Ledger S Procedure.cutoffFirst.tail id ψ := by
  obtain ⟨_,hc,e,he⟩ := alternatives.mpr h
  exact ⟨fun _ ht => hc.first he hd ht,hc.final he hd⟩

theorem no_mass {e : Evidence S} (h : Valid e)
    (hr : UnsolvedTargets.evaporationFromCollapse S) (v : Trial S.F) :
    Tendsto (e.calibration.scene v).mass atTop (𝓝 0) :=
  EvaporationMass.mass_zero h (h.order.mpr (EvaporationStatement.fixed_positive.mp hr).2) v

/-- Data for a permanently unobservable input label do not give a
counterexample to the stronger question. -/
theorem invisible_label (h : Qualified S) :
    Failure (EvaporationTag.experiment S) ∧
      ¬ UnsolvedTargets.evaporationCounterexample (EvaporationTag.experiment S) := by
  have ht := EvaporationTag.excluded h
  exact ⟨ht.1,fun hn => ht.2.2 (EvaporationStatement.Negative.polynomial hn)⟩

theorem visible {e : Evidence S} (h : Valid e) (hi : Calibrated S) : Visible S :=
  hi.visible h.physical.setup

theorem realizable : UnsolvedTargets.evaporationRealizable ↔
    ∃ E : Experiment, EvaporationStatement.Ready E.setup := Iff.rfl

theorem dichotomy (h : UnsolvedTargets.evaporationRealizable) :
    ¬ UnsolvedTargets.evaporationForced ↔ UnsolvedTargets.evaporationCountermodel :=
  EvaporationStatement.dichotomy h

/-- A calibrated object test on one fresh trial and fixed pairs
of radiation modes suffice after the common convergence checks. -/
theorem fixed_detector {e : Evidence S} (h : Valid e) (hi : Calibrated S) (hc : EnergyTight S)
    (v : Trial S.F) {y : K} (hp : 0 < (EvaporationIncoming.late S.D v.ψ v.ψ y y).re) :
    UnsolvedTargets.evaporationFromCollapse S ↔
      Tendsto (e.calibration.scene v).mass atTop (𝓝 0) ∧
      Clear S v.ψ ∧
      ∀ (w : Trial S.F) (i : e.modes),
        Tendsto (fun z => EvaporationInterference.gap (S.D.emission z).radiation
          w.ψ v.ψ (e.basis i) y) Procedure.cutoffFirst.tail (𝓝 0) := by
  rw [clear_iff h.physical.setup.records hi.local_test v.unit]
  exact (EvaporationStatement.specified h hi hc).1.trans
    (EvaporationInterference.fixed h hc v hp)

open EvaporationInterference in
theorem fixed_failure {e : Evidence S} (h : Valid e) (hi : Calibrated S) (hc : EnergyTight S)
    (v : Trial S.F) {y : K} (hp : 0 < (EvaporationIncoming.late S.D v.ψ v.ψ y y).re) :
    UnsolvedTargets.evaporationCounterexample S ↔
      Persistent atTop (e.calibration.scene v).mass ∨
      Alarm S v.ψ ∨
      ∃ (w : Trial S.F) (i : e.modes), Persistent Procedure.cutoffFirst.tail
        (fun z => gap (S.D.emission z).radiation w.ψ v.ψ (e.basis i) y) := by
  rw [alarm_iff h.physical.setup.records hi.local_test v.unit]
  exact (EvaporationStatement.specified h hi hc).2.trans (EvaporationInterference.negative h hc v hp)

/-- A positive answer can be proved without separately proving
trace retention at late time or testing every remnant probability. -/
theorem one_column (v : Trial S.F) :
    UnsolvedTargets.evaporationFromCollapse S ↔
      Calibrated S ∧ EnergyTight S ∧
      ∃ (E : Comparison S) (ι : Type) (b : HilbertBasis ι ℂ K), E.Physical ∧
        FirstStage (I := J) b .cutoffFirst S.D.emission ∧
        KernelCauchy Procedure.cutoffFirst.tail S.D.emission ∧
        Tendsto (E.scene v).mass atTop (𝓝 0) ∧ Clear S v.ψ ∧
        ∃ j, 0 < (EvaporationIncoming.late S.D v.ψ v.ψ (b j) (b j)).re ∧ ∀ w : Trial S.F,
          Windows Procedure.cutoffFirst.tail
            (fun s z => ∑ i ∈ s, ‖(S.D.emission z).radiation w.ψ v.ψ (b i) (b j)‖ ^ 2)
            (EvaporationIncoming.late S.D v.ψ v.ψ (b j) (b j)).re := by
  constructor
  · intro h
    have hi : Calibrated S := h.1
    obtain ⟨_,hc,E,ι,b,he,hf,hk,hm,hr,hs⟩ :=
      (EvaporationInterference.positive v).mp (EvaporationStatement.Positive.polynomial h)
    exact ⟨hi,hc,E,ι,b,he,hf,hk,hm,
      (clear_iff he.setup.records hi.local_test v.unit).mpr hr,hs⟩
  · rintro ⟨hi,hc,E,ι,b,he,hf,hk,hm,hr,hs⟩
    have hx := (EvaporationInterference.positive v).mpr
      ⟨hi.visible he.setup,hc,E,ι,b,he,hf,hk,hm,
        (clear_iff he.setup.records hi.local_test v.unit).mp hr,hs⟩
    exact ⟨hi,hx.2⟩

/-- The polynomial-only test admits the modified two-copy model.
The incoming scalar calibration and metric symmetry each exclude it. -/
theorem modified_label (h : EvaporationQuestion.Ready S) :
    EvaporationQuestion.Negative (EvaporationReadability.modified S) ∧
    ¬ UnsolvedTargets.evaporationCounterexample (EvaporationReadability.modified S) := by
  obtain ⟨e,he⟩ := h.2.2
  exact ⟨EvaporationReadability.counterexample h,
    fun hn => EvaporationReadability.no_source he.physical.setup hn.1.source⟩

end EvaporationProblemChecks

#print axioms EvaporationProblemChecks.visible
#print axioms EvaporationProblemChecks.realizable
#print axioms EvaporationProblemChecks.dichotomy
#print axioms EvaporationProblemChecks.fixed_detector
#print axioms EvaporationProblemChecks.fixed_failure
#print axioms EvaporationProblemChecks.one_column
#print axioms EvaporationProblemChecks.modified_label
#print axioms EvaporationReadability.nonsymmetric
#print axioms EvaporationReadability.no_source
#print axioms EvaporationReadability.not_forced
#print axioms EvaporationReadability.visible
#print axioms EvaporationApparatus.quiet_iff
#print axioms EvaporationApparatus.clear_iff
#print axioms EvaporationApparatus.alarm_iff
#print axioms EvaporationAnchor.Column.row
#print axioms EvaporationAnchor.Column.no_flag
#print axioms EvaporationAnchor.Column.intertwines
#print axioms EvaporationFresh.first_variation
#print axioms EvaporationFresh.derivative_norm
#print axioms EvaporationFresh.reconstruct
#print axioms EvaporationFresh.criterion
#print axioms EvaporationInterference.detector
#print axioms EvaporationInterference.positive
#print axioms EvaporationInterference.fixed
#print axioms EvaporationInterference.negative
#print axioms EvaporationProblemChecks.recovery
#print axioms EvaporationProblemChecks.counterexample
#print axioms EvaporationProblemChecks.incompatible
#print axioms EvaporationProblemChecks.alternatives
#print axioms EvaporationProblemChecks.forced
#print axioms EvaporationProblemChecks.countermodel
#print axioms EvaporationProblemChecks.scattering
#print axioms EvaporationProblemChecks.no_mass
#print axioms EvaporationWeyl.from_gram
#print axioms EvaporationWeyl.entire
#print axioms EvaporationWeyl.Boson.scalar
#print axioms EvaporationWeyl.Boson.same_ray
#print axioms EvaporationWeyl.Boson.identify
#print axioms EvaporationSource.extend
#print axioms EvaporationSource.Laboratory.Matches.identification
#print axioms EvaporationSource.Laboratory.Matches.visible
#print axioms EvaporationSource.Laboratory.Matches.unique
#print axioms EvaporationProblemChecks.scalar_source
#print axioms EvaporationProblemChecks.one_mass
#print axioms EvaporationProblemChecks.different_masses
#print axioms EvaporationProblemChecks.energy_ledger
#print axioms EvaporationAccounting.split_limit
#print axioms EvaporationAccounting.pure_energy
#print axioms EvaporationAccounting.Controlled.ledger
#print axioms EvaporationAccounting.Ledger.state
#print axioms EvaporationAccounting.EnergyTight.at_time
#print axioms EvaporationAccounting.EnergyTight.bondi
#print axioms EvaporationAccounting.Rare.identity
#print axioms EvaporationAccounting.Rare.energy
#print axioms EvaporationAccounting.Rare.escapes
#print axioms EvaporationOffset.phase
#print axioms EvaporationOffset.shift
#print axioms EvaporationOffset.common_mass
#print axioms EvaporationQuestion.one_mass
#print axioms EvaporationQuestion.obstruction
#print axioms EvaporationTag.loss_with_energy
#print axioms EvaporationProblemChecks.invisible_label
#print axioms EvaporationTag.indistinguishable
#print axioms EvaporationTag.physical
#print axioms EvaporationTag.tracked
#print axioms EvaporationTag.bell_bound
#print axioms EvaporationTag.separation
#print axioms EvaporationTag.countermodel_iff
#print axioms EvaporationTag.not_forced
#print axioms EvaporationTag.invisible
#print axioms EvaporationDynamics.Hamiltonian.unique
#print axioms EvaporationDynamics.Theory.schrodinger
#print axioms EvaporationIncoming.Incoming.history
#print axioms EvaporationIncoming.Incoming.intertwines
#print axioms EvaporationIncoming.Incoming.covariance
#print axioms EvaporationIncoming.Incoming.frozen
#print axioms EvaporationIncoming.Incoming.single_clock
#print axioms EvaporationProblem.Valid.leaves_preparations
#print axioms EvaporationQuestion.one_clock
#print axioms EvaporationInput.visible_iff
#print axioms EvaporationStatement.forced_iff
#print axioms EvaporationIncoming.Incident.nonempty
#print axioms EvaporationGeometry.Chart.bianchi
#print axioms EvaporationGeometry.Chart.bondi_unique
#print axioms EvaporationField.Probes.Scalar.locality
#print axioms EvaporationField.Probes.Scalar.quantum
#print axioms EvaporationSpectrum.Wave.unique_scattering
#print axioms EvaporationSpectrum.FinitePower.unique
#print axioms EvaporationSpectrum.FinitePower.packets
#print axioms EvaporationPackets.creation_limit
#print axioms EvaporationRadiation.Port.soft
#print axioms EvaporationBands.ResolvedFlux.reconstruct
#print axioms EvaporationMatching.Counters.Scattering.matches
#print axioms EvaporationCollapse.Setup.Admissible.arbitrarily_large
#print axioms EvaporationCollapse.Setup.Admissible.unbounded
#print axioms EvaporationCollapse.Setup.Admissible.total_energy
#print axioms EvaporationCollapse.Setup.Admissible.detectors
#print axioms EvaporationCollapse.Comparison.Physical.residual_limit
#print axioms EvaporationCollapse.Setup.Admissible.infinite
#print axioms EvaporationCollapse.Setup.Admissible.records_grow
#print axioms EvaporationCollapse.Setup.Calibrated.residual_energy
#print axioms EvaporationCollapse.Comparison.Physical.thermal
#print axioms EvaporationCollapse.Comparison.Physical.mass_loss
#print axioms EvaporationCollapse.Comparison.Physical.cubic
#print axioms EvaporationCollapse.Comparison.Physical.scaled_spectrum
#print axioms EvaporationCollapse.Comparison.Physical.adiabatic
#print axioms EvaporationCollapse.Comparison.Physical.emitted_fraction
#print axioms EvaporationEnergy.generator_criterion
#print axioms EvaporationProblem.qualified_iff
#print axioms EvaporationProblem.Valid.channel
#print axioms EvaporationProblem.Valid.localized
#print axioms EvaporationProblem.Valid.decoupling
#print axioms EvaporationProblem.Valid.consequence
#print axioms EvaporationMass.energetic
#print axioms EvaporationMass.obstruction

open Lean Elab Command

-- Scan every imported evaporation module, including private and
-- generated declarations, and the open targets themselves.
run_cmd do
  let env ← getEnv
  let axiomsOf ← Theory.axiomScan env
  let mut modules : Nat := 0
  let mut thms : Nat := 0
  let mut names := #[``UnsolvedTargets.evaporationFromCollapse,
    ``UnsolvedTargets.evaporationCounterexample, ``EvaporationProblemChecks.recovery,
    ``UnsolvedTargets.evaporationPossible, ``EvaporationProblemChecks.possible,
    ``UnsolvedTargets.evaporationForced, ``UnsolvedTargets.evaporationCountermodel,
    ``EvaporationProblemChecks.forced, ``EvaporationProblemChecks.countermodel,
    ``EvaporationProblemChecks.counterexample, ``EvaporationProblemChecks.incompatible,
    ``EvaporationProblemChecks.alternatives,
    ``EvaporationProblemChecks.scattering, ``EvaporationProblemChecks.no_mass,
    ``EvaporationProblemChecks.one_mass, ``EvaporationProblemChecks.different_masses,
    ``EvaporationProblemChecks.energy_ledger, ``EvaporationProblemChecks.scalar_source,
    ``EvaporationProblemChecks.invisible_label, ``UnsolvedTargets.evaporationRealizable,
    ``EvaporationProblemChecks.visible,
    ``EvaporationProblemChecks.realizable,
    ``EvaporationProblemChecks.dichotomy,
    ``EvaporationProblemChecks.fixed_detector,
    ``EvaporationProblemChecks.fixed_failure,
    ``EvaporationProblemChecks.one_column,
    ``EvaporationProblemChecks.modified_label]
  for mod in env.header.modules, data in env.header.moduleData do
    unless mod.module.toString.startsWith "math.Evaporation" ||
        mod.module.toString.startsWith "physics.Evaporation" do continue
    modules := modules + 1
    for n in data.constNames, ci in data.constants do
      match ci with
      | .axiomInfo _ => throwError "Unexpected axiom {n}"
      | .thmInfo _ => thms := thms + 1
      | _ => pure ()
      names := names.push n
  if modules == 0 || thms == 0 then throwError "Evaporation proofs missing"
  for n in names do
    for a in (← axiomsOf n) do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwError "{n} depends on the unexpected axiom {a}"
  logInfo m!"Checked {modules} evaporation modules and {thms} theorem declarations"
