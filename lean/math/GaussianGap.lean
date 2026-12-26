import Mathlib
import math.Irreducible

/-!
# Gaussian frequency filter for exponential clustering

Integrating the odd-in-time commutator against a Gaussian divided
by time gives an approximate spectral sign. The error beyond a fixed
energy gap has a Gaussian tail. We prove the scalar estimates on the
whole real line, including the removable time singularity almost everywhere.
-/
namespace Theory.GaussianGap
open Real MeasureTheory Set Filter Topology
noncomputable section

def kernel (a t : ℝ) := exp (-1*t^2) * sin (a*t) / t
def response (a : ℝ) := ∫ t, kernel a t

theorem cosine (a : ℝ) :
    (∫ t : ℝ, exp (-1*t^2)*cos (a*t)) = √π * exp (-(a^2)/4) := by
  let c := (a:ℂ)*Complex.I
  have he := integral_cexp_quadratic (b:= -1) (by norm_num) c 0
  have hi := integrable_cexp_quadratic (b:=1) (by norm_num) c 0
  have aux (t : ℝ) : (Complex.exp (-1*(t:ℂ)^2 + c*t + 0)).re =
      exp (-1*t^2)*cos (a*t) := by
    simp [Complex.exp_re,c,Complex.mul_re,Complex.mul_im,sq]
  simp_rw [← aux]
  have h := integral_re hi
  change (∫ t : ℝ, (Complex.exp (-1*(t:ℂ)^2 + c*t + 0)).re) = _ at h
  rw [h,he]
  have e : ((π:ℂ) / -(-1))^(1/2:ℂ) = (√π : ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow pi_pos.le]
    simp
  have hc : 0 - c^2/(4*(-1)) = ((-(a^2)/4 : ℝ) : ℂ) := by
    unfold c
    rw [mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [e,hc,← Complex.ofReal_exp,← Complex.ofReal_mul]
  rfl

theorem integrable (a : ℝ) : Integrable (kernel a) := by
  have hg := integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)
  refine (hg.mul_const |a|).mono' (by apply Measurable.aestronglyMeasurable; unfold kernel; fun_prop)
    (Eventually.of_forall fun t => ?_)
  rw [kernel,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (exp_pos _)]
  by_cases ht : t = 0
  · simp [ht]
  rw [div_le_iff₀ (abs_pos.mpr ht),mul_assoc,← abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sin_le_abs) (exp_pos _).le

theorem derivative (a : ℝ) :
    HasDerivAt response (√π * exp (-(a^2)/4)) a := by
  let D (b t : ℝ) := exp (-1*t^2)*cos (b*t)
  rw [← cosine]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=kernel) (F':=D)
    (x₀:=a) univ_mem (Eventually.of_forall fun x => (integrable x).aestronglyMeasurable)
    (integrable a) (by unfold D; fun_prop) ?_
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)) ?_).2
  · refine Eventually.of_forall fun t b _ => ?_
    dsimp only [D]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  have off : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [off] with t ht
  intro b _
  have h := (((((hasDerivAt_id' b).mul_const t).sin).const_mul (exp (-1*t^2))).div_const t)
  convert! h using 1
  unfold D
  field_simp

theorem evaluate (a : ℝ) :
    response a = √π * (∫ u in (0:ℝ)..a, exp (-(1/4)*u^2)) := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=response) (a:=0) (b:=a) (fun u _ => derivative u) (by
      apply Continuous.intervalIntegrable; fun_prop)
  rw [show response 0 = 0 by simp [response,kernel],sub_zero] at e
  rw [← e,intervalIntegral.integral_const_mul]
  congr 2
  funext u
  ring_nf

theorem tail {a : ℝ} (ha : 0 ≤ a) :
    |π - response a| ≤ √π * (exp (-(a^2)/8) * √(π/(1/8))) := by
  let G (b x : ℝ) := exp (-b*x^2)
  have hi (b : ℝ) (hb : 0 < b) : Integrable (G b) := integrable_exp_neg_mul_sq hb
  have he := intervalIntegral.integral_interval_add_Ioi
    (a:=0) (b:=a) (hi (1/4) (by norm_num)).integrableOn (hi _ (by norm_num)).integrableOn
  have hπ : √π * (∫ t in Ioi (0:ℝ), G (1/4) t) = π := by
    unfold G
    rw [integral_gaussian_Ioi,show π/(1/4) = π*2^2 by ring,
      Real.sqrt_mul pi_pos.le,Real.sqrt_sq (by norm_num)]
    nlinarith [Real.sq_sqrt pi_pos.le]
  have e : π - response a = √π * ∫ t in Ioi a, G (1/4) t := by
    rw [evaluate]
    change π - √π * (∫ t in (0:ℝ)..a, G (1/4) t) = _
    rw [sub_eq_iff_eq_add,← mul_add,add_comm,he,hπ]
  rw [e,abs_of_nonneg (mul_nonneg (by positivity)
    (integral_nonneg (fun _ => (exp_pos _).le)))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have mono : (∫ t in Ioi a, G (1/4) t) ≤ ∫ t in Ioi a, exp (-(a^2)/8) * G (1/8) t := by
    apply setIntegral_mono_on (hi _ (by norm_num)).integrableOn
      ((hi _ (by norm_num)).const_mul _).integrableOn measurableSet_Ioi
    intro t ht
    dsimp only [G]
    rw [← exp_add]
    apply exp_monotone
    nlinarith [pow_le_pow_left₀ ha (mem_Ioi.mp ht).le 2]
  rw [integral_const_mul] at mono
  refine mono.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [← integral_gaussian]
  exact setIntegral_le_integral (hi _ (by norm_num)) (Eventually.of_forall fun _ => (exp_pos _).le)
end
end Theory.GaussianGap
