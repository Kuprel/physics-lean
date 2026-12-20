import math.DiskAmplitude
import math.SqueezeScattering

/-!
# A smooth resonant pulse of prescribed strength

Modulate the derivative of a smooth step by the free phase. The two
linear combinations v+u and v−u evolve with opposite scalar rates,
so their final values are exp(r) and exp(−r). The vacuum survival
probability is cosh(r) raised to the power −d.
-/
namespace Theory.Squeezing
noncomputable section
set_option autoImplicit false
open Complex Filter Topology
open Real (smoothTransition)
open scoped ContDiff ComplexConjugate

def ramp (r t : ℝ) := r * smoothTransition t

theorem ramp_smooth (r : ℝ) : ContDiff ℝ ∞ (ramp r) :=
  contDiff_const.mul smoothTransition.contDiff

theorem ramp_off (r : ℝ) {t : ℝ} (ht : t < 0 ∨ 1 < t) : deriv (ramp r) t = 0 := by
  rcases ht with h | h
  · have eq : ramp r =ᶠ[𝓝 t] fun _ => 0 := (gt_mem_nhds h).mono fun x hx => by
      rw [ramp, smoothTransition.zero_of_nonpos hx.le, mul_zero]
    rw [eq.deriv_eq, deriv_const']
  · have eq : ramp r =ᶠ[𝓝 t] fun _ => r := (lt_mem_nhds h).mono fun x hx => by
      rw [ramp, smoothTransition.one_of_one_le hx.le, mul_one]
    rw [eq.deriv_eq, deriv_const']

def resonant (r : ℝ) : Pulse where
  val t := rotation t * I * (deriv (ramp r) t / 2 : ℂ)
  property := by
    constructor
    · have hr : ContDiff ℝ ∞ rotation := by
        exact ((ofRealCLM.contDiff.comp contDiff_id.neg).mul contDiff_const).cexp.pow 2
      exact (hr.mul contDiff_const).mul
        ((ofRealCLM.contDiff.comp (contDiff_infty_iff_deriv.mp (ramp_smooth r)).2).div_const _)
    · apply HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1))
      intro t ht
      simp only [Set.mem_Icc, not_and_or, not_le] at ht
      simp [ramp_off r ht]

theorem resonant_cover (r : ℝ) : Covers (resonant r) (-1) 2 := by
  constructor
  · intro t ht
    simp [resonant, ramp_off r (show t < 0 ∨ 1 < t by left; linarith)]
  · intro t ht
    simp [resonant, ramp_off r (show t < 0 ∨ 1 < t by right; linarith)]

theorem resonant_drive (r t : ℝ) :
    interaction (resonant r).val t = (deriv (ramp r) t / 2 : ℂ) := by
  rw [interaction, resonant]
  dsimp
  calc
    _ = (rotation t * conj (rotation t)) * (-I * I) * (deriv (ramp r) t / 2 : ℂ) := by ring
    _ = _ := by rw [rotation_unit, neg_mul, I_mul_I, neg_neg, one_mul, one_mul]

theorem resonant_v (r : ℝ) : v (interaction (resonant r).val) (-1) 2 = Real.cosh r := by
  let j := interaction (resonant r).val
  have hj : Continuous j := interaction_cont (resonant r).property.1.continuous
  have p (s : ℝ) := ((ramp_smooth r).differentiable (by simp) s).hasDerivAt.ofReal_comp
  have plus (s : ℝ) : HasDerivAt
      (fun t => (v j (-1) t + u j (-1) t) * exp (-(ramp r t:ℂ))) 0 s := by
    apply (((v_rate (-1) hj s).add (u_rate (-1) hj s)).mul (p s).neg.cexp).congr_deriv
    simp only [Pi.add_apply, Pi.neg_apply, j, resonant_drive, map_div₀, conj_ofReal, map_ofNat]
    ring
  have minus (s : ℝ) : HasDerivAt
      (fun t => (v j (-1) t - u j (-1) t) * exp (ramp r t)) 0 s := by
    apply (((v_rate (-1) hj s).sub (u_rate (-1) hj s)).mul (p s).cexp).congr_deriv
    simp only [Pi.sub_apply, j, resonant_drive, map_div₀, conj_ofReal, map_ofNat]
    ring
  have a := is_const_of_deriv_eq_zero (fun s => (plus s).differentiableAt)
    (fun s => (plus s).deriv) 2 (-1)
  have b := is_const_of_deriv_eq_zero (fun s => (minus s).differentiableAt)
    (fun s => (minus s).deriv) 2 (-1)
  have hv : v j (-1) (-1) = 1 := by rw [v, pair_initial _ hj]
  have hu : u j (-1) (-1) = 0 := by rw [u, pair_initial _ hj]
  have h₁ : ramp r 2 = r := by rw [ramp, smoothTransition.one_of_one_le (by norm_num), mul_one]
  have h₀ : ramp r (-1) = 0 := by rw [ramp, smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
  simp only [hv,hu,h₁,h₀,ofReal_zero,neg_zero,exp_zero,add_zero,sub_zero,mul_one] at a b
  rw [exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_ne_zero _), one_mul] at a
  rw [← eq_div_iff (exp_ne_zero _), one_div, ← exp_neg] at b
  change v j (-1) 2 = _
  rw [Real.cosh_eq, ofReal_div, ofReal_add, ofReal_exp, ofReal_exp, ofReal_neg, ofReal_ofNat]
  linear_combination a / 2 + b / 2

theorem resonant_probability (d : ℕ) (r : ℝ) :
    ‖factor d (interaction (resonant r).val) (-1) 2‖^2 = (Real.cosh r ^ d)⁻¹ := by
  rw [factor_norm d (interaction_cont (resonant r).property.1.continuous), resonant_v,
    norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos r)]

end
end Theory.Squeezing
