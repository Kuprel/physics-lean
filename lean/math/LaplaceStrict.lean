import math.LaplaceDerivative

/-!
# Strict moment bounds for a Laplace measure with unbounded support

Positivity on every upper tail excludes equality in the mean and
variance bounds, independently of any density assumption.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {F G : ℝ → ℝ} {μ ν : Measure ℝ} {t a b x : ℝ}

def Tails (μ : Measure ℝ) := ∀ b, 0 < μ (Ioi b)

theorem Tails.integral_pos (h : Tails μ) (b : ℝ) {f : ℝ → ℝ} (j : Integrable f μ)
    (v : 0 ≤ᵐ[μ] f) (u : ∀ x, b < x → 0 < f x) :
    0 < ∫ x, f x ∂μ :=
  (integral_pos_iff_support_of_nonneg_ae v j).mpr ((h b).trans_le
    (measure_mono fun _ e => (u _ e).ne'))

theorem Tails.moment_pos (h : Tails μ) (r : Represents F μ) (k : ℕ) (p : 0 < t) :
    0 < average μ k t := by
  refine h.integral_pos 0 (r.average_finite k p) ?_ (fun _ v => by positivity)
  filter_upwards [r.support] with x b using mul_nonneg (pow_nonneg b _) (exp_pos _).le

theorem Tails.mean (h : Tails μ) (r : Represents F μ) (p : 0 < t) (b : ∀ᵐ x ∂μ, a ≤ x) :
    a*F t < average μ 1 t := by
  rw [← sub_pos,average,r.value _ p,← integral_const_mul,
    ← integral_sub (r.average_finite 1 p) ((r.finite _ p).const_mul _)]
  refine h.integral_pos a ((r.average_finite 1 p).sub ((r.finite _ p).const_mul a)) ?_ ?_
  · filter_upwards [b] with x q
    simp only [Pi.zero_apply,pow_one,← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr q) (exp_pos _).le
  intro x q
  simp only [pow_one,← sub_mul]
  exact mul_pos (sub_pos.mpr q) (exp_pos _)

theorem Tails.variance (h : Tails μ) (r : Represents F μ) (p : 0 < t) (a : ℝ) :
    0 < average μ 2 t - (2*a)*average μ 1 t + a^2*F t := by
  have j : Integrable (fun x => x^2*exp (-t*x) - 2*a*(x^1*exp (-t*x))) μ :=
    (r.average_finite 2 p).sub ((r.average_finite 1 p).const_mul (2*a))
  have i := (r.finite t p).const_mul (a^2)
  rw [average,average,r.value _ p,← integral_const_mul,← integral_const_mul,
    ← integral_sub (r.average_finite 2 p) ((r.average_finite 1 p).const_mul _),
    ← integral_add j i]
  have e (x : ℝ) : x^2*exp (-t*x)-2*a*(x^1*exp (-t*x))+a^2*exp (-t*x) =
      (x-a)^2*exp (-t*x) := by ring
  refine h.integral_pos a (j.add i) ?_ ?_
  · filter_upwards with x
    simp only [Pi.zero_apply,e]
    positivity
  intro x q
  simp only [e]
  exact mul_pos (sq_pos_of_pos (sub_pos.mpr q)) (exp_pos _)

end
end Theory.LaplaceTests
