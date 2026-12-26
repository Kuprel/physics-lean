import math.SpectralEnergy
import math.SharpMass

/-!
# The future cone is equivalent to nonnegative energy for all observers

For signature (−,+,+,+), the energy measured along a future timelike v
is −p·v. A spacelike p with nonnegative time component admits an explicit
timelike separating observer. We use the closed supports of the measures
before quantifying over observers, to avoid an uncountable union of null sets.
-/
namespace Theory.FutureSpectrum

open MeasureTheory SpinFrame TranslationAlgebra JointMomentum SpectralEnergy Matrix
noncomputable section

def cone : Set Four := {p | 0 ≤ p 0 ∧ Wigner.interval p ≤ 0}
def Observer (v : Four) := 0 < v 0 ∧ Wigner.interval v < 0
def energy (v : Four) : Parameter := - SharpMass.paired v

def spaceSq (p : Four) := (p 1)^2 + (p 2)^2 + (p 3)^2
def spatial (p v : Four) := p 1 * v 1 + p 2 * v 2 + p 3 * v 3

theorem closed : IsClosed cone := by
  rw [cone,Set.ofPred_and]
  apply IsClosed.inter (isClosed_le continuous_const (continuous_apply 0))
  have c : Continuous Wigner.interval := by unfold Wigner.interval; fun_prop
  exact isClosed_le c (continuous_const (y := (0 : ℝ)))

theorem eval (p v : Four) : energy v p = p 0 * v 0 - spatial p v := by
  change -(p ⬝ᵥ (Gauge.metric *ᵥ v)) = _
  simp [Gauge.metric, mulVec, dotProduct, Fin.sum_univ_four, spatial]
  ring

theorem inside (p : Four) : p ∈ cone ↔ 0 ≤ p 0 ∧ spaceSq p ≤ (p 0)^2 := by
  unfold cone spaceSq Wigner.interval
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro h
  constructor <;> intro h' <;> linarith

theorem observer (v : Four) : Observer v ↔ 0 < v 0 ∧ spaceSq v < (v 0)^2 := by
  unfold Observer spaceSq Wigner.interval
  apply and_congr_right
  intro h
  constructor <;> intro h' <;> linarith

theorem cauchy (p v : Four) : (spatial p v)^2 ≤ spaceSq p * spaceSq v := by
  unfold spatial spaceSq
  linarith only [sq_nonneg (p 1 * v 2 - p 2 * v 1), sq_nonneg (p 1 * v 3 - p 3 * v 1),
    sq_nonneg (p 2 * v 3 - p 3 * v 2)]

theorem dual (p : Four) : p ∈ cone ↔ ∀ v, Observer v → 0 ≤ energy v p := by
  rw [inside]
  constructor
  · rintro ⟨hp,hs⟩ v hv
    obtain ⟨h0,ht⟩ := (observer _).mp hv
    have h := (cauchy p v).trans (mul_le_mul hs ht.le
      (by unfold spaceSq; positivity) (sq_nonneg _))
    rw [← mul_pow] at h
    rw [eval]
    nlinarith [mul_nonneg hp h0.le]
  · intro h
    have hp : 0 ≤ p 0 := by
      have e := h ![1,0,0,0] (by
        change 0 < (1 : ℝ) ∧ -(1 : ℝ)^2 + 0^2 + 0^2 + 0^2 < 0
        norm_num)
      simpa [eval,spatial] using e
    refine ⟨hp, ?_⟩
    by_contra! hn
    have hs : 0 < spaceSq p := (sq_nonneg _).trans_lt hn
    have ht : p 0 < Real.sqrt (spaceSq p) := by
      nlinarith [Real.sq_sqrt hs.le, Real.sqrt_nonneg (spaceSq p)]
    obtain ⟨t,hl,hr⟩ := exists_between ht
    let v : Four := ![spaceSq p,t * p 1,t * p 2,t * p 3]
    have hv : Observer v := by
      rw [observer]
      refine ⟨hs,?_⟩
      have he : spaceSq v = t^2 * spaceSq p := by simp [spaceSq,v]; ring
      rw [he]
      change t^2 * spaceSq p < spaceSq p ^ 2
      have hg : t^2 < spaceSq p := by nlinarith [Real.sq_sqrt hs.le]
      exact (mul_lt_mul_of_pos_right hg hs).trans_eq (sq _).symm
    have he : energy v p = (p 0 - t) * spaceSq p := by
      rw [eval]
      simp [v,spatial,spaceSq]
      ring
    exact (not_lt.mpr (h v hv)) (he.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hl) hs))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : Action E)

/-- Equivalence with nonnegative quadratic forms on the full domains
of all future timelike Stone generators. -/
theorem support_iff :
    (∀ x, (law T x).support ⊆ cone) ↔ ∀ v, Observer v → Positive T (energy v) := by
  constructor
  · intro h v hv
    apply (halfspace T _).mpr
    intro x
    filter_upwards [Measure.support_mem_ae (μ := law T x)] with p hp
    exact (dual p).mp (h x hp) v hv
  · intro h x p hp
    apply (dual p).mpr
    intro v hv
    have a := (halfspace T _).mp (h v hv) x
    exact Measure.support_subset_of_isClosed (isClosed_le continuous_const (energy v).continuous)
      (μ := law T x) a hp

theorem cone_iff :
    (∀ x, ∀ᵐ p ∂law T x, 0 ≤ p 0 ∧ Wigner.interval p ≤ 0) ↔
      ∀ v, Observer v → Positive T (energy v) := by
  rw [← support_iff]
  constructor
  · exact fun h x => Measure.support_subset_of_isClosed closed (h x)
  · intro h x
    filter_upwards [Measure.support_mem_ae (μ := law T x)] with p hp
    exact h x hp

end
end Theory.FutureSpectrum
