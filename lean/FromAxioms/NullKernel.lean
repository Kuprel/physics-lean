import FromAxioms.NullEntropy

/-!
# Bounds on the free-scalar null entropy kernel

The cubic lower bound on sinh removes the polynomial in the modular
frequency, including at zero. The remaining weights are geometric
means of auxiliary probabilities. For the Fourier modes it suffices
to control the Euclidean row norms at each radius by an integrable
majorant. The phase can depend on both indices.
-/
namespace FromAxioms.NullEntropy
open Set Filter Topology MeasureTheory Real
open scoped ComplexConjugate
noncomputable section

theorem cubic {x : ℝ} (hx : 0 < x) : x + x^3/6 ≤ sinh x := by
  let f := fun t : ℝ => sinh t - t - t^3/6
  have hd (t : ℝ) : HasDerivAt f (cosh t - 1 - 3*t^2/6) t := by
    simpa [f] using! ((hasDerivAt_sinh t).sub (hasDerivAt_id' t)).sub
      (((hasDerivAt_id' t).pow 3).div_const 6)
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope _ _ hx
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have he : t/2 ≤ sinh (t/2) := self_le_sinh_iff.mpr (half_pos ht.1).le
  have hcosh : cosh t = cosh (t/2)^2 + sinh (t/2)^2 := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using cosh_two_mul (t/2)
  have h0 : 0 ≤ cosh t - 1 - 3*t^2/6 := by
    nlinarith only [hcosh,cosh_sq_sub_sinh_sq (t/2),
      pow_le_pow_left₀ (half_pos ht.1).le he 2]
  rw [h,sub_zero,le_div_iff₀ hx,zero_mul] at h0
  simp [f] at h0
  linarith

theorem kernel_bound (x : ℝ) : thermal x * (x^2 + 1) ≤ 1/π := by
  have pos (u : ℝ) (h : 0 < u) : thermal u*(u^2+1) ≤ 1/π := by
    have hs : 0 < sinh (π*u) := sinh_pos_iff.mpr (by positivity)
    rw [thermal,if_neg h.ne',div_mul_eq_mul_div,div_le_div_iff₀ hs pi_pos,one_mul]
    have he : 6 ≤ π^2 := by nlinarith [pi_gt_three]
    have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ π*u^3 by positivity)
    linarith only [cubic (mul_pos pi_pos h),hh]
  rcases lt_trichotomy x 0 with h|h|h
  · simpa [thermal,h.ne,(neg_pos.mpr h).ne',sinh_neg] using pos (-x) (neg_pos.mpr h)
  · simp [h,thermal]
  exact pos x h

variable {ι : Type*} {μ : Measure ℝ}

def amplitude (μ : Measure ℝ) (f : ℝ → ℝ → ℂ) := ∫ r, ‖mode f r‖ ∂μ

theorem phase_bound (μ : Measure ℝ) (α : ℝ) (f : ℝ → ℝ → ℂ) :
    Complex.normSq (∫ r, wave α f r ∂μ) ≤ amplitude μ f ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [wave,phase,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,amplitude] using!
    norm_integral_le_integral_norm (μ:=μ) (wave α f)

theorem row {f : ι → ℝ → ℝ → ℂ} {g : ℝ → ℝ}
    (hi : ∀ j, Integrable (fun r => ‖mode (f j) r‖) μ)
    (hg : Integrable g μ)
    (bound : ∀ s : Finset ι, ∀ᵐ r ∂μ, √(∑ j ∈ s, ‖mode (f j) r‖^2) ≤ g r)
    (s : Finset ι) :
    ∑ j ∈ s, amplitude μ (f j)^2 ≤ (∫ r, g r ∂μ)^2 := by
  let w := fun j => amplitude μ (f j)
  let N := ∑ j ∈ s, (w j)^2
  have hn : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : N ≤ √N * ∫ r, g r ∂μ := by
    rw [← integral_const_mul]
    have ea : N = ∫ r, ∑ j ∈ s, w j*‖mode (f j) r‖ ∂μ := by
      rw [integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
      exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,pow_two]; rfl
    conv_lhs => rw [ea]
    refine integral_mono_ae (integrable_finsetSum _ (fun j _ => (hi j).const_mul _))
      (hg.const_mul _) ?_
    filter_upwards [bound s] with r hr
    exact (Real.sum_mul_le_sqrt_mul_sqrt s w (fun j => ‖mode (f j) r‖)).trans
      (mul_le_mul_of_nonneg_left hr (sqrt_nonneg _))
  change N ≤ _
  nlinarith only [sq_sqrt hn,h,sq_nonneg (√N - ∫ r, g r ∂μ)]
end
end FromAxioms.NullEntropy
