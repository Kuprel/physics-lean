import CheckMoments

/-!
# Removing the choice of phase in a sufficient mass gap test

A continuous, fully supported phase mixture can be tested directly.
The conclusion is a gap in the chosen phase. The converse need not
hold if a different phase is gapless. The reading uses a common word
of field labels and Schwartz tests even when the Hilbert spaces vary.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

section
open WilsonMoments

abbrev FieldWord (L : FieldLabels) := List (L.carrier × YangMills.TestFunction)

variable {H : HilbertSpace} {L : FieldLabels}

def expectation (A : WightmanTheory H L) (w : FieldWord L) : ℂ :=
  ⟪A.fields.vacuum.val,(A.fields.vector w).val⟫_ℂ

theorem expectation_eq (A : WightmanTheory H L) (w : FieldWord L) :
    expectation A w =
      A.fields.vacuumExpectation (fun i => (w.get i).1) (fun i => (w.get i).2) := by
  unfold FieldSystem.vacuumExpectation expectation
  simp only [Prod.mk.eta,List.ofFn_get]

def reading (A : WightmanTheory H L) (w : FieldWord L) (t : ℝ) : ℝ :=
  let x := (A.fields.vector w).val
  (⟪x,A.translations.operator (WilsonTime.along t) x⟫_ℂ).re

theorem reading_continuous (A : WightmanTheory H L) (w : FieldWord L) :
    Continuous (reading A w) := by
  let x := (A.fields.vector w).val
  have c : Continuous WilsonTime.along := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (f := fun t : ℝ => (WilsonTime.along t).ofLp)
    apply continuous_pi
    intro i
    change Continuous fun t : ℝ => (PiLp.single 2 (Fin.last 3) t : Spacetime) i
    simp only [PiLp.single_apply]
    by_cases hi : i = Fin.last 3
    · simp only [ite_eq_left hi]
      exact continuous_id
    · simp only [ite_eq_right hi]
      exact continuous_const
  exact Complex.continuous_re.comp
    ((continuous_const (y := x)).inner (𝕜 := ℂ) ((A.translations.stronglyContinuous x).comp c))

theorem reading_bound (A : WightmanTheory H L) (w : FieldWord L) (t : ℝ) :
    ‖reading A w t‖ ≤ reading A w 0 := by
  let x := (A.fields.vector w).val
  have b : reading A w 0 = ‖x‖ * ‖x‖ := by
    unfold reading
    dsimp only
    rw [show WilsonTime.along 0 = 0 by ext; simp [WilsonTime.along],
      A.translations.identity,ContinuousLinearMap.id_apply,inner_self_eq_norm_sq_to_K]
    change ((‖x‖ : ℂ)^2).re = _
    rw [← Complex.ofReal_pow,Complex.ofReal_re,sq]
  rw [b]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm x _).trans ?_)
  rw [A.translations.unitary]

end

section
open WilsonMoments

variable {H : HilbertSpace} {L : FieldLabels} {A : WightmanTheory H L}

/-- The scaled differences have the required convexity separately in
each Wightman phase. This step needs no gap and no choice of vacuum sector. -/
theorem reading_law (a : A.Axioms) (w : FieldWord L) (τ : ℝ) :
    DropLaw (average τ (reading A w)) := by
  let x := (A.fields.vector w).val
  let μ := A.energyMomentum.diagonal x
  have m : Measurable time := by unfold time; fun_prop
  have e : reading A w = fun t => (charFun (μ.map time) t).re := by
    funext t
    change (⟪x,A.translations.operator (WilsonTime.along t) x⟫_ℂ).re = _
    rw [← a.w0.spectralRepresentation,charFun_apply_real,integral_map m.aemeasurable (by fun_prop)]
    congr 1
    unfold charFun
    apply integral_congr_ae
    filter_upwards with p
    simp only [WilsonTime.along,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,
      Complex.ofReal_mul]
    rfl
  rw [e,average_eq]
  exact sample_law (by unfold weight; fun_prop) (ae_of_all _ fun _ => weight_range (sq_nonneg _))

def adjointWord (A : WightmanTheory H L) (w : FieldWord L) :=
  w.reverse.map fun p => (A.adjointLabel p.1,conjugateTest p.2)

theorem adjointWord_eq (a : A.Axioms) (w v : FieldWord L) :
    ⟪(A.fields.vector w).val,(A.fields.vector v).val⟫_ℂ =
      expectation A (adjointWord A w ++ v) := by
  induction w generalizing v with
  | nil => rfl
  | cons p w ih =>
    rw [FieldSystem.vector,a.w1.adjoint]
    change ⟪(A.fields.vector w).val,
      (A.fields.vector ((A.adjointLabel p.1,conjugateTest p.2) :: v)).val⟫_ℂ = _
    rw [ih]
    simp [adjointWord,List.append_assoc]

end

section
variable {H H' : HilbertSpace} {L : FieldLabels} {A : WightmanTheory H L}
  (B : WightmanTheory H' L)

def moveWord (z : Spacetime) (w : FieldWord L) : FieldWord L :=
  w.map fun p => (p.1,B.poincare.onTests (B.poincare.pureTranslation z) p.2)

theorem common_test (A : WightmanTheory H L) (z : Spacetime) (f : YangMills.TestFunction) :
    A.poincare.onTests (A.poincare.pureTranslation z) f =
    B.poincare.onTests (B.poincare.pureTranslation z) f := by
  apply SchwartzMap.ext
  intro x
  rw [A.poincare.pullback,B.poincare.pullback,
    (A.poincare.translationCoordinates z).1,(A.poincare.translationCoordinates z).2,
    (B.poincare.translationCoordinates z).1,(B.poincare.translationCoordinates z).2]

theorem translation_word (a : A.Axioms)
    (fixed : ∀ z v, A.poincare.onLabels (A.poincare.pureTranslation z) v = v)
    (z : Spacetime) (w : FieldWord L) :
    A.translations.operator z (A.fields.vector w).val =
      (A.fields.vector (moveWord B z w)).val := by
  rw [← A.translationCompatibility]
  induction w with
  | nil => exact a.w2.vacuumInvariant _
  | cons p w ih =>
    let g := A.poincare.pureTranslation z
    have d : (⟨A.poincare.onStates g (A.fields.vector w).val,
        a.w2.domainInvariant g (A.fields.vector w).property⟩ : A.fields.domain) =
        A.fields.vector (moveWord B z w) := Subtype.ext ih
    rw [FieldSystem.vector,a.w2.fieldCovariance,fixed,common_test B A,d]
    rfl

/-- Write the phase reading as a single ordinary vacuum expectation with
the same field labels and tests for all phases. -/
theorem reading_eq (a : A.Axioms)
    (fixed : ∀ z v, A.poincare.onLabels (A.poincare.pureTranslation z) v = v)
    (adj : A.adjointLabel = B.adjointLabel) (w : FieldWord L) (t : ℝ) :
    reading A w t =
      (expectation A (adjointWord B w ++ moveWord B (WilsonTime.along t) w)).re := by
  have e : adjointWord A w = adjointWord B w := by simp only [adjointWord,adj]
  unfold reading
  dsimp only
  rw [translation_word B a fixed,adjointWord_eq a,e]

end

section
open WilsonMoments

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {L : FieldLabels} {A : X → Σ H : HilbertSpace, WightmanTheory H L}

/-- Average the correlations before performing the three-sample test. -/
def mixture (μ : Measure X) (A : X → Σ H : HilbertSpace, WightmanTheory H L)
    (w : FieldWord L) (t : ℝ) := ∫ i, reading (A i).2 w t ∂μ

theorem mixture_test (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (a : ∀ i, (A i).2.Axioms) (w : FieldWord L)
    (c : ∀ t, Continuous fun i => reading (A i).2 w t) (τ : ℝ) :
    Halves (average τ (mixture μ A w)) ↔ ∀ i, Halves (average τ (reading (A i).2 w)) := by
  obtain ⟨K,b⟩ := (isCompact_range (c 0)).bddAbove
  let f := fun i : X => reading (A i).2 w
  have bd (i : X) (t : ℝ) : ‖f i t‖ ≤ K :=
    (reading_bound (A i).2 w t).trans (b (mem_range_self i))
  have m (i : X) : Measurable (f i) := (reading_continuous (A i).2 w).measurable
  have j : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable c m
  have c' (n : ℕ) : Continuous (fun i => average τ (f i) n) :=
    continuous_of_dominated (F := f) (μ := timeLaw τ n) (fun i => (m i).aestronglyMeasurable)
      (fun i => ae_of_all _ (bd i)) (integrable_const K) (ae_of_all _ c)
  have e : average τ (mixture μ A w) = fun n => ∫ i, average τ (f i) n ∂μ := by
    funext n
    have k : Integrable (Function.uncurry f) (μ.prod (timeLaw τ n)) :=
      Integrable.of_bound j.aestronglyMeasurable K (ae_of_all _ fun p => bd p.1 p.2)
    exact (integral_integral_swap k).symm
  rw [e]
  exact WilsonMoments.mixture_iff μ c' (fun i => reading_law (a i) w τ)

end

section
open WilsonMoments
variable {T : Hierarchy C}

theorem continuous_reading (A : T.Character → Σ H : HilbertSpace, WightmanTheory H T.labels)
    (a : ∀ i, (A i).2.Axioms) (fixed : ∀ i z v,
      (A i).2.poincare.onLabels ((A i).2.poincare.pureTranslation z) v = v)
    (adj : ∀ i, (A i).2.adjointLabel = T.theory.adjointLabel)
    (c : ∀ w : Word T, Continuous fun i => expectation (A i).2 w)
    (w : Word T) (t : ℝ) : Continuous fun i => reading (A i).2 w t := by
  have e (i) := reading_eq T.theory (a i) (fixed i) (adj i) w t
  simp_rw [e]
  exact Complex.continuous_re.comp (c _)

/-- The unconditioned real-time experiment suffices. The average can
include inequivalent phases and phase-dependent stationary weights. -/
theorem gap_from_mixture (h : T.Reconstructed)
    (A : T.Character → Σ H : HilbertSpace, WightmanTheory H T.labels)
    (a : ∀ i, (A i).2.Axioms)
    (sel : A T.selected = ⟨T.H,T.theory⟩)
    (c : ∀ w : Word T, ∀ t, Continuous fun i => reading (A i).2 w t)
    {τ : ℝ} (ht : 0 < τ)
    (b : ∀ w : Word T, CompactWord T w →
      Halves (average τ (mixture T.phaseMeasure A w))) :
    Disjoint (operatorEnergies T) (Ioo 0 τ⁻¹) := by
  have := h.normalized
  have := h.fullSupport
  apply (real_samples_gap h ht).mpr
  intro w cw
  have k := ((mixture_test T.phaseMeasure a w (c w) τ).mp (b w cw)) T.selected
  have e := congrArg (fun p : Σ H : HilbertSpace, WightmanTheory H T.labels =>
    reading p.2 w) sel
  change reading (A T.selected).2 w = reading T.theory w at e
  rw [e] at k
  exact k

end

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.reading_law
#print axioms WilsonPublicCheck.mixture_test
#print axioms WilsonPublicCheck.gap_from_mixture
