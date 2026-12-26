import Mathlib
import math.Irreducible

/-! # The Wallis contribution to the linearized BCS gap integral

Frullani differences at successive odd and even integers give the
logarithms in Wallis' product. Their pointwise sum is the integrable
correction to (1 - exp(-x))/x in the thermal kernel.
-/
namespace Theory.Pairing
open MeasureTheory Real Set Filter Topology
noncomputable section

def base (x : ℝ) := (1 - exp (-x)) / x
def correction (x : ℝ) := base x * exp (-x) / (1+exp (-x))
def step (a x : ℝ) := x⁻¹ * (exp (-(a*x)) - exp (-((a+1)*x)))
def pair (n : ℕ) (x : ℝ) := step (2*n+1) x - step (2*n+1+1) x

theorem base_bound {x : ℝ} (h : 0 < x) : 0 ≤ base x ∧ base x ≤ 1 := by
  unfold base
  refine ⟨div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) h.le,
    (div_le_iff₀ h).mpr ?_⟩
  linarith [Real.add_one_le_exp (-x)]

theorem step_eq (a x : ℝ) : step a x = exp (-(a*x))*base x := by
  rw [step,base,show -((a+1)*x) = -(a*x) + -x by ring, exp_add]
  ring

theorem step_int {a : ℝ} (ha : 0 < a) : IntegrableOn (step a) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)
    (by unfold step; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [step_eq,Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (base_bound hx).1), neg_mul]
  exact mul_le_of_le_one_right (exp_pos _).le (base_bound hx).2

theorem frullani {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), step a x) = log ((a+1)/a) := by
  have hc : Continuous (fun x : ℝ => exp (-x)) := by fun_prop
  have hz : Tendsto (fun x : ℝ => exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [step] using! Frullani.integral_Ioi_eq (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    ha (show 0 < a+1 by positivity) hz tendsto_exp_neg_atTop_nhds_zero (step_int ha)

theorem pair_eq (n : ℕ) (x : ℝ) :
    pair n x = base x * exp (-x) * (1-exp (-x)) * (exp (-x)^2)^n := by
  have h : exp (-((2*(n:ℝ)+1)*x)) = exp (-x) * (exp (-x)^2)^n := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← exp_add]
    push_cast
    ring_nf
  rw [pair,step_eq,step_eq,show -((2*(n:ℝ)+1+1)*x) = -((2*n+1)*x) + -x by ring,
    exp_add,h]
  ring

theorem pair_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ pair n x := by
  have hp := (base_bound hx).1
  have hn : 0 ≤ 1-exp (-x) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  rw [pair_eq]
  positivity

theorem series {x : ℝ} (hx : 0 < x) :
    HasSum (fun n => pair n x) (correction x) := by
  have hl : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
  have he := exp_pos (-x)
  have ht := (hasSum_geometric_of_lt_one (sq_nonneg (exp (-x)))
    (show exp (-x)^2 < 1 by nlinarith)).mul_left (base x * exp (-x) * (1-exp (-x)))
  simp_rw [pair_eq]
  convert! ht using 1
  rw [correction,show 1-exp (-x)^2 = (1-exp (-x))*(1+exp (-x)) by ring]
  have hp := sub_pos.mpr hl
  field_simp

theorem pair_int (n : ℕ) : IntegrableOn (pair n) (Ioi 0) :=
  (step_int (show 0 < 2*(n:ℝ)+1 by positivity)).sub (step_int (by positivity))

theorem wallis :
    HasSum (fun n => ∫ x in Ioi (0:ℝ), pair n x) (log (π/2)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n =>
    setIntegral_nonneg measurableSet_Ioi fun x hx => pair_pos n hx)]
  refine (tendsto_prod_pi_div_two.log (by positivity)).congr fun k => ?_
  rw [Real.log_prod (fun i _ => by positivity)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : 0 < 2*(n:ℝ)+1 := by positivity
  have h' : 0 < 2*(n:ℝ)+1+1 := by positivity
  unfold pair
  rw [integral_sub (step_int h) (step_int h'),frullani h,frullani h',
    show 2*(n:ℝ)+1+1+1 = 2*n+3 by ring,show 2*(n:ℝ)+1+1 = 2*n+2 by ring,
    log_mul (by positivity) (by positivity), sub_eq_add_neg, ← log_inv, inv_div]

theorem correction_integral :
    (∫ x in Ioi (0:ℝ), correction x) = log (π/2) := by
  have h : Summable fun n => ∫ x in Ioi (0:ℝ), ‖pair n x‖ := by
    refine wallis.summable.congr fun n => ?_
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx =>
      (Real.norm_of_nonneg (pair_pos n hx)).symm
  rw [← wallis.tsum_eq,integral_tsum_of_summable_integral_norm pair_int h]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => (series hx).tsum_eq.symm

theorem correction_int : IntegrableOn correction (Ioi 0) := by
  by_contra h
  have e := correction_integral
  rw [integral_undef h] at e
  exact (Real.log_pos (by linarith [Real.pi_gt_three] : 1 < π/2)).ne e
end
end Theory.Pairing
