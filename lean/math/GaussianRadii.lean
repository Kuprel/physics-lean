import Mathlib

/-!
# The radius and the momentum magnitude of a spherical Gaussian

Use the dimensionless position x = r/s and Fourier variable y = s p/ℏ.
The unitary Fourier transform in these variables is its own inverse
on this real even packet. Both radial laws include the 3D Jacobian.
-/
namespace Theory.GaussianRadii
open MeasureTheory Set Real
open scoped RealInnerProductSpace
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)
def packet (x : Space) := Complex.exp (-(1/2 : ℂ) * ‖x‖^2)

theorem transform (y : Space) :
    (∫ x : Space, packet x * Complex.exp (-Complex.I * (⟪y,x⟫ : ℂ))) =
      (2*π : ℂ)^(3/2 : ℂ) * packet y := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (b := (1/2 : ℂ)) (by norm_num) (-Complex.I) y
  simp only [packet,← Complex.exp_add]
  rw [h, finrank_euclideanSpace_fin]
  norm_num [Complex.I_sq]
  congr 2 <;> ring

theorem weight (x : Space) : ‖packet x‖^2 = exp (-‖x‖^2) := by
  rw [packet, Complex.norm_exp, sq, ← Real.exp_add]
  congr 1
  simp [← Complex.ofReal_pow, Complex.mul_re]
  ring

def shell (r : ℝ) := (4 / √π) * (r^2 * exp (-r^2))

theorem radial (f : ℝ → ℝ) :
    (∫ x : Space, (π * √π)⁻¹ * ‖packet x‖^2 * f ‖x‖) =
      ∫ r in Ioi (0:ℝ), shell r * f r := by
  simp_rw [weight]
  rw [integral_fun_norm_addHaar (volume : Measure Space)
    (fun r => (π * √π)⁻¹ * exp (-r^2) * f r)]
  simp only [Space, finrank_euclideanSpace_fin, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3),
    smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat, Nat.reduceSub]
  rw [← mul_assoc, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (fun r => by unfold shell; field_simp))

theorem moment (n : ℕ) :
    (∫ r in Ioi (0:ℝ), shell r * r^n) = (4 / √π) * (1/2 * Gamma ((↑(2+n:ℕ)+1)/2)) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (↑(2+n:ℕ):ℝ))
    (by norm_num) (by push_cast; linarith)
  rw [← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [shell, rpow_natCast, rpow_two, pow_add]
  ring

theorem normalized : (∫ r in Ioi (0:ℝ), shell r) = 1 := by
  have h := moment 0
  norm_num at h
  rw [h, show (3:ℝ)/2 = 1/2+1 by norm_num, Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
    Gamma_one_half_eq]
  field_simp
  norm_num

theorem first : (∫ r in Ioi (0:ℝ), shell r * r) = 2 / √π := by
  have h := moment 1
  norm_num [show (4:ℝ)/2 = 1+1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one] at h
  rw [h]
  ring

theorem second : (∫ r in Ioi (0:ℝ), shell r * r^2) = 3/2 := by
  rw [moment]
  push_cast
  rw [show ((4:ℝ)+1)/2 = 1/2+1+1 by norm_num, Gamma_add_one (by norm_num),
    Gamma_add_one (by norm_num),Gamma_one_half_eq]
  field_simp
  ring

def variance := 3/2 - 4/π
def mean (s : ℝ) := ∫ r in Ioi (0:ℝ), shell r * (s*r)
def spread (s : ℝ) :=
  √((∫ r in Ioi (0:ℝ), shell r * (s*r)^2) - mean s ^ 2)

theorem positive : 0 < variance := by
  rw [variance,sub_pos,div_lt_iff₀ pi_pos]
  linarith [pi_gt_three]

theorem mean_eq (s : ℝ) : mean s = s * (2 / √π) := by
  unfold mean
  simp_rw [mul_left_comm (shell _) s]
  rw [integral_const_mul,first]

theorem spread_eq {s : ℝ} (hs : 0 < s) : spread s = s * √variance := by
  unfold spread
  simp_rw [mul_pow, mul_left_comm (shell _) (s^2)]
  rw [integral_const_mul,second,mean_eq,mul_pow,div_pow,sq_sqrt pi_pos.le,
    show s^2 * (3/2) - s^2 * (2^2/π) = s^2 * variance by unfold variance; ring,
    sqrt_mul (sq_nonneg _), sqrt_sq hs.le]

/-- The resolution R is an upper bound on the radial standard deviation. -/
theorem resolution {s h c R : ℝ} (hs : 0 < s) (hh : 0 < h) (hc : 0 < c)
    (hr : spread s ≤ R) :
    spread (h*c/s) * spread s = (3/2 - 4/π) * h*c ∧
    (3/2 - 4/π) * h*c ≤ spread (h*c/s) * R := by
  have e : spread (h*c/s) * spread s = variance * h*c := by
    rw [spread_eq hs,spread_eq (by positivity),mul_mul_mul_comm,← sq,sq_sqrt positive.le]
    field_simp
  exact ⟨e, e.ge.trans (mul_le_mul_of_nonneg_left hr (sqrt_nonneg _))⟩

end
end Theory.GaussianRadii
