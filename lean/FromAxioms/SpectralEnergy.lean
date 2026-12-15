import FromAxioms.JointMomentum

/-!
# Positivity of a generator and the half-space of its spectral measure

Use the bounded form R*B on the parametrized graph of a Stone generator.
Testing on the negative part of its spectral function detects negative
energies without differentiating a general state or assuming a finite moment.
-/
namespace FromAxioms.SpectralEnergy

open MeasureTheory Complex TranslationAlgebra TranslationCoordinates JointMomentum
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

section Compact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]

/-- Positivity of the bounded quadratic form is exactly almost everywhere
positivity of the real part in every vector measure. -/
theorem test_nonneg (Φ : C(X, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E)) (f : C(X, ℂ)) :
    (∀ v : E, 0 ≤ (⟪v, Φ f v⟫_ℂ).re) ↔
    ∀ x, ∀ᵐ u ∂VectorMeasure.law Φ x, 0 ≤ (f u).re := by
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · let g (u : X) := max (-(f u).re) 0
    have c : Continuous g := (continuous_re.comp f.continuous).neg.max continuous_const
    let k : C(X, ℂ) := ⟨fun u => ↑(g u), continuous_ofReal.comp c⟩
    have e (u : X) : ((star k * (f * k)) u).re = -(g u ^ 3) := by
      change (starRingEnd ℂ ↑(g u) * (f u * ↑(g u))).re = _
      rw [conj_ofReal, mul_re, mul_re, ofReal_im, ofReal_re]
      unfold g
      rcases le_total (-(f u).re) 0 with ht|ht
      · rw [max_eq_right ht]; ring
      · rw [max_eq_left ht]; ring
    have i : 0 ≤ ∫ u, -(g u ^ 3) ∂VectorMeasure.law Φ x := by
      simp_rw [← e]
      rw [VectorMeasure.integral_real, map_mul, map_mul, map_star, mul_apply_eq_comp,
        mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      exact h (Φ k x)
    rw [integral_neg, neg_nonneg] at i
    have hg : 0 ≤ (fun u => g u ^ 3) := fun u => pow_nonneg (le_max_right _ _) _
    have hi := (c.pow 3).integrable_of_hasCompactSupport (μ := VectorMeasure.law Φ x)
      (HasCompactSupport.of_compactSpace _)
    have z := (integral_eq_zero_iff_of_nonneg hg hi).mp (le_antisymm i (integral_nonneg hg))
    filter_upwards [z] with u hu
    change g u ^ 3 = 0 at hu
    have hz : g u = 0 := by
      by_contra hn
      exact pow_ne_zero 3 hn hu
    exact neg_nonpos.mp ((le_max_left _ _).trans_eq hz)
  · rw [← VectorMeasure.integral_real]
    exact integral_nonneg_of_ae (h x)

end Compact

theorem separate_real {a b : ℝ}
    (h : ∀ t : ℝ, exp (↑(t * a) * I) = exp (↑(t * b) * I)) : a = b := by
  by_contra hn
  let t := Real.pi / (a-b)
  have e : (↑(t*a) : ℂ) * I - ↑(t*b) * I = ↑Real.pi * I := by
    rw [← sub_mul, ← ofReal_sub, ← mul_sub, div_mul_cancel₀ _ (sub_ne_zero.mpr hn)]
  have k := exp_pi_mul_I
  rw [← e, exp_sub, h, div_self (exp_ne_zero _)] at k
  norm_num at k

variable (T : Action E) (L : Parameter)

theorem linear_frequency (u : Spectrum T) (h : Regular T u) (hr : r T L u ≠ 0) :
    frequency T L u = L (momentum T u) := by
  apply separate_real
  intro t
  rw [← phase T L t u hr, character T u h (t • L), smul_apply, smul_eq_mul]

def weight : C(Spectrum T, ℂ) := star (r T L) * b T L

theorem weight_sign (u : Spectrum T) (hr : r T L u ≠ 0) :
    0 ≤ (weight T L u).re ↔ 0 ≤ frequency T L u := by
  rw [weight, ContinuousMap.mul_apply, ContinuousMap.star_apply, star_def,
    frequency, div_re, ← add_div, le_div_iff₀ (normSq_pos.mpr hr), zero_mul, mul_re,
    conj_re, conj_im, neg_mul, sub_neg_eq_add, mul_comm (r T L u).re, mul_comm (r T L u).im]

/-- Nonnegativity on the full domain of the (possibly unbounded) generator. -/
def Positive := ∀ x : (H T L).domain, 0 ≤ (⟪x.val, H T L x⟫_ℂ).re

theorem graph_form : Positive T L ↔
    ∀ v : E, 0 ≤ (⟪v, calculus T (weight T L) v⟫_ℂ).re := by
  have e (x : (H T L).domain) :
      (⟪H T L x + I • x.val, calculus T (weight T L) (H T L x + I • x.val)⟫_ℂ).re =
      (⟪x.val, H T L x⟫_ℂ).re := by
    rw [weight, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, first, second]
  constructor
  · intro h v
    obtain ⟨x,rfl⟩ := StoneCayley.parametrize (Stone.self_adjoint (axis T L)) v
    exact (e x).symm ▸ h x
  · intro h x
    rw [← e x]
    exact h _

theorem halfspace :
    Positive T L ↔ ∀ x, ∀ᵐ p ∂law T x, 0 ≤ L p := by
  rw [graph_form, test_nonneg]
  apply forall_congr'
  intro x
  rw [law, ae_map_iff (JointMomentum.measurable T).aemeasurable
    (isClosed_le continuous_const L.continuous).measurableSet]
  have a := regular T x
  have b' := denominator T x L
  constructor
  · intro h
    filter_upwards [a, b', h] with u hu hr hh
    rw [← linear_frequency T L u hu hr, ← weight_sign T L u hr]
    exact hh
  · intro h
    filter_upwards [a, b', h] with u hu hr hh
    rw [weight_sign T L u hr, linear_frequency T L u hu hr]
    exact hh

end
end FromAxioms.SpectralEnergy
