import math.ModularSpectrum

/-!
# The Dedekind product at a positive inverse temperature

The parameter on the upper half-plane is i b/(2π). We use the
positive real product, so the modular weight is a positive square root.
-/
namespace Theory.ThermalCircle
noncomputable section
set_option autoImplicit false
open ModularSpectrum ModularForm Real

def tau (b : ℝ) : ℂ := (↑(b/(2*π)) : ℂ) * Complex.I

def level (b a : ℝ) (n : ℕ) := exp (-b*((n:ℝ)+a))

def euler (b : ℝ) := ∏' n, (1 - level b 1 n)

def dedekind (b : ℝ) := exp (-b/24) * euler b

variable {b : ℝ}

theorem level_sum (hb : 0 < b) (a : ℝ) : Summable (level b a) := by
  have h := summable_geometric_of_lt_one (exp_pos (-b)).le (exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  refine (h.mul_right (exp (-b*a))).congr fun n => ?_
  rw [level,← exp_natCast_mul,← exp_add]
  ring_nf

theorem level_test (hb : 0 < b) (a s : ℝ) :
    Multipliable (fun n => 1 + s * level b a n) :=
  multipliable_one_add_of_summable ((level_sum hb a).mul_left s).norm

theorem euler_product (hb : 0 < b) :
    HasProd (fun n => 1 - level b 1 n) (euler b) := by
  simpa only [neg_one_mul,sub_eq_add_neg,euler] using (level_test hb 1 (-1)).hasProd

theorem upper (hb : 0 < b) : tau b ∈ UpperHalfPlane.upperHalfPlaneSet := by
  change 0 < (tau b).im
  simp only [tau,Complex.mul_I_im,Complex.ofReal_re]
  positivity

theorem phase (b : ℝ) :
    2 * (π:ℂ) * Complex.I * tau b = ↑(-b) := by
  have u : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  rw [tau,← mul_assoc,mul_right_comm _ Complex.I, mul_assoc,Complex.I_mul_I]
  push_cast
  field_simp

theorem eta_real (hb : 0 < b) : eta (tau b) = (dedekind b:ℂ) := by
  have f : Function.Periodic.qParam 24 (tau b) = (↑(exp (-b/24)) : ℂ) := by
    rw [Function.Periodic.qParam,phase,Complex.ofReal_exp]
    push_cast
    rfl
  have g (n : ℕ) : eta_q n (tau b) = (↑(level b 1 n) : ℂ) := by
    rw [eta_q_eq_pow,phase,← Complex.ofReal_exp,← Complex.ofReal_pow,
      ← exp_natCast_mul,level,Nat.cast_succ,mul_comm]
  have h := (euler_product hb).map Complex.ofRealHom Complex.continuous_ofReal
  rw [eta,f,dedekind,Complex.ofReal_mul]
  congr 1
  apply HasProd.tprod_eq
  simpa only [Function.comp_def,Complex.ofRealHom_eq_coe,Complex.ofReal_sub,
    Complex.ofReal_one,g] using h

theorem positive (hb : 0 < b) : 0 < dedekind b := by
  have a : dedekind b ≠ 0 := Complex.ofReal_ne_zero.mp (by
    rw [← eta_real hb]
    exact eta_ne_zero (upper hb))
  refine lt_of_le_of_ne (mul_nonneg (exp_pos _).le (tprod_nonneg fun n => ?_)) (Ne.symm a)
  rw [sub_nonneg,level,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem dual_pos (hb : 0 < b) : 0 < dual b := by unfold dual; positivity

theorem inversion (hb : 0 < b) : tau (dual b) = -1 / tau b := by
  have u : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have v : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [eq_div_iff (show tau b ≠ 0 from
    UpperHalfPlane.ne_zero ⟨_,upper hb⟩),tau,tau,dual,mul_mul_mul_comm,Complex.I_mul_I]
  push_cast
  field_simp
  norm_num

theorem sqrt_size (z : ℂ) : ‖Complex.sqrt z‖ = √‖z‖ := by
  rw [Complex.sqrt,Real.sqrt_eq_rpow,← Complex.norm_cpow_real]
  simp [one_div]

theorem exchange (hb : 0 < b) :
    dedekind (dual b) = √(b/(2*π)) * dedekind b := by
  have e : eta (tau (dual b)) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (tau b) * eta (tau b)) := by
    rw [inversion hb]
    exact eta_comp_eq_csqrt_I_inv (upper hb)
  have ht : ‖tau b‖ = b/(2*π) := by
    rw [tau,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [eta_real (dual_pos hb),eta_real hb] at e
  simpa only [norm_mul,norm_inv,sqrt_size,Complex.norm_I,
    ht,Real.sqrt_one,inv_one,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (positive hb),abs_of_pos (positive (dual_pos hb))] using congrArg norm e

end
end Theory.ThermalCircle
