import FromAxioms.HistoryMotion
import FromAxioms.IntervalEnergy
import FromAxioms.SpectralEnergy

/-!
# From the vacuum energy floor to local cyclicity and exchange

The time evolution is uniquely reconstructed from the translated histories.
Use S3 only on its differentiable states, with vacuum energy zero. Stone's
theorem and the spectral calculus supply every energy distribution, including
those of histories outside the generator domain. No spectral measure or
Fourier identity for the translated histories is an input.

As elsewhere, the component and pulse hypotheses in the exchange law
are separate from the reconstruction of translations.
-/
namespace FromAxioms.HistoryEnergy
open TranslationAlgebra (Action axis)
open MeasureTheory SpinFrame SpectralUniqueness
  HistorySpectrum LaboratoryLimit HistoryMotion LocalVacuum
noncomputable section

section Energy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : Stone.Flow E)

/-- Translation of a source uses positive phase. State evolution in
the opposite direction has the conventional derivative −iH. -/
def floor := ∀ x y : E, HasDerivAt (fun t : ℝ => T.U (-t) x) (-Complex.I • y) 0 →
  0 ≤ (inner ℂ x y).re

/-- Reuse the joint spectral theorem for one time orbit. The auxiliary
parameters act trivially. Only the time component of momentum is used. -/
def lift : Action E where
  U L := T.U (L (Pi.single 0 1))
  zero x := T.zero x
  add _ _ x := T.add _ _ x
  strong x := (T.strong x).comp
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1 : Four)).continuous)

def time := JointMomentum.coord 0

omit [CompleteSpace E] in
theorem along (t : ℝ) : (lift T).U (t • time) = T.U t := by
  change T.U ((t • time) (Pi.single 0 1)) = _
  simp [time,JointMomentum.coord]

omit [CompleteSpace E] in
theorem positive : floor T ↔ SpectralEnergy.Positive (lift T) time := by
  constructor
  · intro h x
    apply h
    have he := Stone.at_zero (axis (lift T) time) x
    simp only [axis,along] at he
    exact he
  · intro h x y hy
    let F := axis (lift T) time
    have he : HasDerivAt (fun t => F.U t x) (-Complex.I • y) 0 := by
      simp only [F,axis,along]
      exact hy
    let v : (Stone.generator F).domain := ⟨x,he.differentiableAt⟩
    have eq := smul_right_injective E (neg_ne_zero.mpr Complex.I_ne_zero)
      ((Stone.at_zero F v).unique he)
    rw [← eq]
    exact h v

def distribution (x : E) := (JointMomentum.law (lift T) x).map time

theorem support (h : floor T) (x : E) : ∀ᵐ p ∂distribution T x, 0 ≤ p := by
  apply (ae_map_iff (p := fun p : ℝ => 0 ≤ p) time.continuous.aemeasurable
    (isClosed_le continuous_const continuous_id).measurableSet).mpr
  exact (SpectralEnergy.halfspace _ _).mp ((positive T).mp h) x

theorem fourier (x : E) (t : ℝ) :
    inner ℂ x (T.U t x) = ∫ p, wave p t ∂distribution T x := by
  have hc : Continuous fun p : ℝ => wave p t := by unfold wave; fun_prop
  rw [← along T t,← JointMomentum.characteristic,charFunDual_apply,distribution,
    integral_map time.continuous.aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    dsimp only
    rw [smul_apply,smul_eq_mul,Complex.ofReal_mul,wave]
    ring_nf

theorem measured (h : floor T) (x : E) :
    autocorrelation (fun t => inner ℂ x (T.U t x)) := by
  refine ⟨distribution T x,by unfold distribution; infer_instance,
    fun K _ => integral_nonneg_of_ae (ae_restrict_of_ae (support T h x)),fourier T x⟩

end Energy

variable {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [AddCommGroup F] [Module ℂ F] (B : Histories A ι F) (s : State A) (d : ℝ × ℝ)

def correlation (a : A) (t : ℝ) := s.mean (star a * shift B d t a)

/-- The two tests involve only histories, translations and scalar
expectations. Neither mentions a Hilbert space or a spectral measure. -/
def tests := continuousTests B s d ∧ ∀ a, IntervalEnergy.readings (correlation B s d a)

theorem overlap (T : Stone.Flow s.model.F) (h : implements B s d T) (a : A) (t : ℝ) :
    inner ℂ (s.model.j a) (T.U t (s.model.j a)) = correlation B s d a t := by
  rw [h,s.model.gram]
  rfl

/-- The measured inequalities are equivalent to S3 on all states with
a derivative. Existence of the implementing flow is proved separately. -/
theorem stability (T : Stone.Flow s.model.F) (h : implements B s d T) :
    (∀ a, IntervalEnergy.readings (correlation B s d a)) ↔ floor T := by
  rw [positive]
  have he := IntervalEnergy.iff_floor (axis (lift T) time) s.model.j s.model.dense
  have eq (a : A) (r : ℝ) :
      inner ℂ (s.model.j a) ((axis (lift T) time).U (-r) (s.model.j a)) =
        correlation B s d a r := by
    simp only [axis,neg_neg,along]
    exact overlap B s d T h a r
  simp_rw [eq] at he
  exact he

theorem spectra (hc : compose B) (inv : ∀ t u a, s.mean (B.move t u a) = s.mean a)
    (h : tests B s d) (a : A) : autocorrelation (correlation B s d a) := by
  obtain ⟨T,hT,_⟩ := reconstruction B s d hc inv h.1
  have hs := measured T ((stability B s d T hT).mp h.2) (s.model.j a)
  simp_rw [overlap B s d T hT] at hs
  exact hs

def experiments := tests B s (1,0) ∧ tests B s (0,1)

theorem diagonal (hc : compose B) (inv : ∀ t u a, s.mean (B.move t u a) = s.mean a)
    (h : experiments B s) : Diagonal B s where
  first a := by
    have hi := spectra B s (1,0) hc inv h.1 a
    unfold correlation shift at hi
    simpa only [mul_one,mul_zero] using hi
  second a := by
    have hi := spectra B s (0,1) hc inv h.2 a
    unfold correlation shift at hi
    simpa only [mul_one,mul_zero] using hi

open QubitFromModel QuantumConsequences QuantumTheory LabInterference LaboratoryCluster
  HistoryStatistics
variable {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {X : Set V} {M : Model ρ X systems H} {ops : Family systems}
  (rules : Rules M ops) (P : Samples ops A)

/-- MapID general-spin-statistics. The energy and continuity tests can
be performed on the history averages. The Fourier representation for
the translations of histories is a conclusion. -/
theorem general_spin_statistics (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : generated A) (hc : compose B) (hu : uniform rules P B) :
    (∃ s : State A, approximable rules P s) ∧
    ∃ D : Port (ops 2), ∀ s : State A, approximable rules P s →
      experiments B s → ∃ T : Translates s B, Law B s T D E := by
  obtain ⟨ha,D,hd⟩ := HistorySpectrum.general_spin_statistics B rules P E h hc hu
  exact ⟨ha,D,fun state hs he => hd state hs
    (diagonal B state hc (stationary rules P B state hs hu) he)⟩

end
end FromAxioms.HistoryEnergy
