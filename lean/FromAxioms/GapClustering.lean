import FromAxioms.GaussianGap

/-!
# From the gap and a propagation estimate to exponential decay

Time is rescaled by the propagation speed. The connected coefficients
are the real parts of the excited spectral overlaps. Integrating their
sine sum against the Gaussian sign filter controls their sum at time
zero. Both decay rates are independent of the size of the system.
-/
namespace FromAxioms.GaussianGap
open Real Set MeasureTheory Filter
noncomputable section
variable {ι : Type*} [Fintype ι] (c ω : ι → ℝ) {d M γ : ℝ}
def oddPart (t : ℝ) := ∑ i, c i * sin (ω i*t)

theorem filter_bound (hd : 0 ≤ d) (hm : 0 ≤ M)
    (locality : ∀ t, |oddPart c ω t| ≤ M*|t| * exp (|t|-d)) :
    |∑ i, c i * response (ω i * √d)| ≤
      2*M * exp (-d/4) * √(π/(1/2)) := by
  let F (t : ℝ) := ∑ i, c i * kernel (ω i * √d) t
  have e : (∫ t, F t) = ∑ i, c i * response (ω i * √d) := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => (integrable _).const_mul _)]
    simp only [integral_const_mul,response]
  have h (t : ℝ) : |F t| ≤ 2*M * exp (-d/4) * exp (-(1/2)*t^2) := by
    have eq : F t = exp (-1*t^2) * oddPart c ω (√d*t) / t := by
      rw [oddPart,Finset.mul_sum,Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [kernel,mul_assoc (ω i)]; ring
    rw [eq,abs_div,abs_mul,abs_of_pos (exp_pos _)]
    by_cases ht : t = 0
    · rw [ht,abs_zero,div_zero]; positivity
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (locality _) (exp_pos _).le) (abs_nonneg _)).trans ?_
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    have h1 : -1*t^2 + (√d*|t| - d) ≤ -d/2 + -(1/2)*t^2 := by
      nlinarith [sq_nonneg (√d - |t|),sq_abs t,sq_sqrt hd]
    have h2 : √d ≤ 2*exp (d/4) := by
      nlinarith [Real.add_one_le_exp (d/4),sq_nonneg (√d-1),Real.sq_sqrt hd]
    calc
      _ = M * √d * exp (-1*t^2 + (√d*|t|-d)) := by
        rw [exp_add]
        field_simp
      _ ≤ M * (2 * exp (d/4)) * exp (-d/2 + -(1/2)*t^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hm) (exp_monotone h1)
          (exp_pos _).le (by positivity)
      _ = _ := by
        rw [exp_add,← mul_assoc,show M * (2 * exp (d/4)) * exp (-d/2) =
          2*M * exp (-d/4) by
            rw [show -d/4 = d/4 + -d/2 by ring,exp_add]; ring]
  rw [← e,← Real.norm_eq_abs,← integral_gaussian,← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul _)
    (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using h t))

theorem cluster (hd : 0 ≤ d) (hm : 0 ≤ M) (hg : 0 < γ) (gap : ∀ i, γ ≤ ω i)
    (locality : ∀ t, |oddPart c ω t| ≤ M*|t| * exp (|t|-d)) :
    π * |∑ i, c i| ≤ 2*M * exp (-d/4) * √(π/(1/2)) +
      (∑ i, |c i|) * (√π * (exp (-(γ^2)*d/8) * √(π/(1/8)))) := by
  let F := ∑ i, c i * response (ω i * √d)
  have h (i : ι) : |π - response (ω i * √d)| ≤
      √π * (exp (-(γ^2)*d/8) * √(π/(1/8))) := by
    have hi := hg.trans_le (gap i)
    refine (tail (show 0 ≤ ω i * √d by positivity)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply exp_monotone
    rw [mul_pow,sq_sqrt hd]
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le (gap i) 2) hd]
  rw [show π * |∑ i, c i| = |π * ∑ i, c i| by rw [abs_mul,abs_of_pos pi_pos]]
  have e : π * (∑ i, c i) = F + ∑ i, c i * (π - response (ω i * √d)) := by
    unfold F
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e,Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add (filter_bound c ω hd hm locality) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
end
end FromAxioms.GaussianGap
