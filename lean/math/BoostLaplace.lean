import Mathlib
import math.Irreducible

/-!
# Positive inertial energies for logarithmic waves

The derivative of a boost mode is a Laplace transform on k > 0. First
compute it for real damping by the Gamma integral. Analytic continuation
in the right half-plane retains the sign of the inertial frequencies.
-/

namespace Theory.BoostLaplace
noncomputable section
open MeasureTheory Set Filter Topology Complex

def power (s : ℝ) : ℂ := I * s
def weight (s k : ℝ) := Complex.exp (-(Real.log k : ℂ) * power s)
def kernel (s : ℝ) (z : ℂ) (k : ℝ) := weight s k * Complex.exp (-(z * k))
def integral (s : ℝ) (z : ℂ) := ∫ k in Ioi (0:ℝ), kernel s z k

theorem norm_weight (s k : ℝ) : ‖weight s k‖ = 1 := by
  simp [weight,power,Complex.norm_exp]

theorem norm_kernel (s : ℝ) (z : ℂ) (k : ℝ) :
    ‖kernel s z k‖ = Real.exp (-z.re * k) := by
  simp [kernel,norm_weight,Complex.norm_exp]

theorem measurable (s : ℝ) (z : ℂ) : Measurable (kernel s z) := by
  unfold kernel weight
  fun_prop

theorem finite (s : ℝ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (kernel s z) (Ioi 0) := by
  apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 0).mono'
    (measurable s z).aestronglyMeasurable
  exact ae_of_all _ fun k => (norm_kernel s z k).le

theorem moment {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun k => k * Real.exp (-b*k)) (Ioi 0) := by
  have hh := half_pos hb
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hh) 0).const_mul (b/2)⁻¹).mono'
    (by exact (show Continuous (fun k => k * Real.exp (-b*k)) by fun_prop).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  change 0 < k at hk
  rw [Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hh,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp ((b/2)*k))) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,show b/2*k + -b*k = -(b/2)*k by ring]

def domain := {z : ℂ | 0 < z.re}

theorem analytic (s : ℝ) : AnalyticOnNhd ℂ (integral s) domain := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const continuous_re)
  intro z hz
  change 0 < z.re at hz
  let U := {w : ℂ | z.re / 2 < w.re}
  have hu : U ∈ 𝓝 z := continuous_re.continuousAt.eventually (lt_mem_nhds (half_lt_self hz))
  let slope := fun w (k : ℝ) => -(k:ℂ) * kernel s w k
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kernel s)
    (F' := slope) hu (Eventually.of_forall fun _ => (measurable _ _).aestronglyMeasurable)
    (finite s hz) (by exact (measurable_ofReal.neg.mul (measurable s z)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      change 0 < k at hk
      intro w hw
      dsimp only [slope]
      rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hk.le,norm_kernel]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (show z.re / 2 < w.re from hw).le) hk.le)) hk.le)
    (moment (half_pos hz)) (by
      refine ae_of_all _ fun k w _ => ?_
      have h := (((hasDerivAt_id' w).mul_const (k:ℂ)).neg.cexp).const_mul (weight s k)
      convert! h using 1
      simp [slope,kernel]
      ring)
  exact hd.2.differentiableAt.differentiableWithinAt

theorem gamma_ne (s : ℝ) : Gamma (1 - power s) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by simp [power])

theorem real_axis (s : ℝ) {r : ℝ} (hr : 0 < r) :
    integral s r = (r:ℂ) ^ (power s - 1) * Gamma (1 - power s) := by
  have he := integral_cpow_mul_exp_neg_mul_Ioi (a := 1 - power s) (by simp [power]) hr
  rw [one_div,inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hr.le]; exact Real.pi_pos.ne),
    ← cpow_neg,neg_sub] at he
  rw [← he,integral]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k hk
  change 0 < k at hk
  dsimp only
  rw [kernel,weight,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hk.ne'),← ofReal_log hk.le]
  congr 2
  ring

theorem formula (s : ℝ) {z : ℂ} (hz : 0 < z.re) :
    integral s z = z ^ (power s - 1) * Gamma (1 - power s) := by
  have ha : AnalyticOnNhd ℂ (fun w : ℂ => w ^ (power s - 1) * Gamma (1 - power s)) domain := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
    intro w hw
    exact ((differentiableAt_id.cpow_const (mem_slitPlane_iff.mpr (Or.inl hw))).mul
      (differentiableAt_const _)).differentiableWithinAt
  have hc : IsPreconnected domain := (convex_halfSpace_gt reLm.isLinear 0).isPreconnected
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun he => (show 1 < x from hx).ne' (Complex.ofReal_eq_one.mp he)
  have eq : ∀ᶠ t : ℝ in 𝓝[>] 1, integral s t =
      (t:ℂ) ^ (power s - 1) * Gamma (1 - power s) := by
    filter_upwards [self_mem_nhdsWithin] with t ht using real_axis s (zero_lt_one.trans ht)
  exact (analytic s).eqOn_of_preconnected_of_frequently_eq ha hc
    (show (1:ℂ) ∈ domain by simp [domain]) (ht.frequently eq.frequently) hz

end
end Theory.BoostLaplace
