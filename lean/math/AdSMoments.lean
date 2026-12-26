import math.AdSJacobi
import math.HermiteMoments

/-!
# Completeness of the radial polynomials

Their triangular recurrence controls all moments. After extension by zero
from the unit interval we use the Fourier uniqueness argument from the
oscillator proof. No Jacobi completeness theorem is assumed.
-/
namespace Theory.AdSNormal
open MeasureTheory Set Filter
noncomputable section

theorem moments_interval {g : ℝ → ℂ} (hg : IntegrableOn g (Ioo 0 1))
    (hz : ∀ n : ℕ, (∫ x in Ioo (0:ℝ) 1, (x:ℂ)^n * g x) = 0) :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), g x = 0 := by
  let s := Ioo (0:ℝ) 1
  have hs : MeasurableSet s := measurableSet_Ioo
  have hi := hg.integrable_indicator hs
  have hb (d : ℝ) : Integrable (fun x => Real.exp (d*|x|) * ‖s.indicator g x‖) := by
    have hc : Continuous (fun x : ℝ => Real.exp (d*|x|)) := by fun_prop
    have hj := IntegrableOn.mul_continuousOn_of_subset hg.norm hc.continuousOn hs
      isCompact_Icc Ioo_subset_Icc_self
    apply (hj.integrable_indicator hs).congr
    filter_upwards with x
    unfold s
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · simp [indicator_of_mem hx,mul_comm]
    · simp [indicator_of_notMem hx]
  have he (n : ℕ) : (∫ x : ℝ, (x:ℂ)^n * s.indicator g x) = 0 := by
    rw [← hz n, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    unfold s
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  have hf := Oscillator.moments_unique hi hb he
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae hf] with x hx h
  rwa [indicator_of_mem hx] at h

theorem poly_total {a b : ℝ} (hb : 0 < b) (ha : 0 < a)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Ioo 0 1))
    (hz : ∀ n : ℕ, (∫ x in Ioo (0:ℝ) 1, (poly b a n x:ℂ) * g x) = 0) :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), g x = 0 := by
  apply moments_interval hg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hi (k : ℕ) : IntegrableOn (fun x : ℝ => (coeff b a n k:ℂ) * ((x:ℂ)^k * g x))
        (Ioo 0 1) := by
      have hc : Continuous (fun x : ℝ => (x:ℂ)^k) := by fun_prop
      have hj := hg.mul_continuousOn_of_subset hc.continuousOn measurableSet_Ioo
        isCompact_Icc Ioo_subset_Icc_self
      simpa only [IntegrableOn,mul_comm (g _) _] using hj.const_mul (coeff b a n k:ℂ)
    have e := hz n
    simp only [poly,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
      Finset.sum_mul, mul_assoc] at e
    rw [integral_finsetSum _ (fun k _ => hi k), Finset.sum_range_succ] at e
    have ht : (∑ k ∈ Finset.range n, ∫ x in Ioo (0:ℝ) 1,
        (coeff b a n k:ℂ) * ((x:ℂ)^k * g x)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [integral_const_mul,ih k (Finset.mem_range.mp hk),mul_zero]
    rw [ht, zero_add, integral_const_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (Complex.ofReal_ne_zero.mpr (coeff_ne hb ha le_rfl))

end
end Theory.AdSNormal
