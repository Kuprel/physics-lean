import math.LaplaceMeasure
import math.RadialShellBounds

/-!
# All moments of a positive Laplace law at positive times

A smaller damping parameter pays for any fixed number of derivatives.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {F G : ℝ → ℝ} {μ ν : Measure ℝ} {t a b x : ℝ}

def average (μ : Measure ℝ) (k : ℕ) (t : ℝ) := ∫ x, x^k*exp (-t*x) ∂μ

theorem Represents.average_finite (r : Represents F μ) (k : ℕ) (p : 0 < t) :
    Integrable (fun x => x^k*exp (-t*x)) μ := by
  have q := half_lt_self p
  refine ((r.finite _ (half_pos p)).const_mul
    ((k.factorial:ℝ)/(t-t/2)^k)).mono' (by fun_prop) ?_
  filter_upwards [r.support] with x a
  rw [Real.norm_of_nonneg (by positivity)]
  exact RadialShell.damp k q a

theorem Represents.differentiate (r : Represents F μ) (k : ℕ) (p : 0 < t) :
    HasDerivAt (average μ k) (-average μ (k+1) t) t := by
  have h := half_pos p
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s x => x^k*exp (-s*x))
    (F':=fun s x => -(x^(k+1)*exp (-s*x)))
    (lt_mem_nhds (half_lt_self p))
    (Eventually.of_forall fun _ => by fun_prop)
    (r.average_finite k p) (by fun_prop)
    (by
      filter_upwards [r.support] with x a
      intro s b
      have q : t/2 < s := b
      rw [norm_neg,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg q.le) a)) (by positivity))
    (r.average_finite (k+1) h)
    (by
      filter_upwards with x
      intro s _
      refine (((hasDerivAt_id' s).neg.mul_const x).exp.const_mul (x^k)).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring)
  exact d.2.congr_deriv (integral_neg _)

theorem Represents.derivative (r : Represents F μ) (p : 0 < t) :
    HasDerivAt F (-average μ 1 t) t := by
  apply (r.differentiate 0 p).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds p] with s q
  simp only [r.value s q,average,pow_zero,one_mul]

end
end Theory.LaplaceTests
