import math.DropletIntegral

/-!
# Differential identities for the one-form kernels

Write W = (a,b)/(a²+b²+y²)², so that the one-form components
are (−W₂,W₁). Only the longitudinal and vertical derivatives
are needed to compute the curl and the two height equations.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false

def wind (a b y : ℝ) := a / den a b y ^ 2
def along (a b y : ℝ) := 1 / den a b y ^ 2 - 4 * a^2 / den a b y ^ 3
def liftRate (a b y : ℝ) := -4*y*a / den a b y ^ 3

variable (a b : ℝ) {y : ℝ} (hy : 0 < y)
include hy

theorem wind_x : HasDerivAt (fun t => wind t b y) (along a b y) a := by
  have h : HasDerivAt (fun s => den s b y) (2*a) a := by
    simpa [den] using (((hasDerivAt_id' a).pow 2).add_const (b^2)).add_const (y^2)
  have hp := den_pos a b hy
  apply ((hasDerivAt_id' a).div (h.pow 2) (pow_ne_zero _ hp.ne')).congr_deriv
  simp only [Pi.pow_apply, along]
  field_simp
  ring

theorem wind_y : HasDerivAt (wind a b) (liftRate a b y) y := by
  have h : HasDerivAt (fun s => den a b s) (2*y) y := by
    simpa [den] using ((hasDerivAt_id' y).pow 2).const_add (a^2+b^2)
  have hp := den_pos a b hy
  apply ((hasDerivAt_const y a).div (h.pow 2) (pow_ne_zero _ hp.ne')).congr_deriv
  simp only [Pi.pow_apply, liftRate]
  field_simp
  ring

theorem curl_rate : y * (along a b y + along b a y) = -height a b y := by
  rw [along, along, height, den_flip b]
  have hp := den_pos a b hy
  field_simp
  unfold den
  ring

theorem bound_wind : |wind a b y| ≤ 1/y^3 := by
  have hp := den_pos a b hy
  rw [wind, abs_div, abs_of_pos (pow_pos hp _),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ = y^2 * (y*|a|) := by ring
    _ ≤ den a b y * den a b y := mul_le_mul (vertical_le a b y) (cross_le a b y)
      (by positivity) hp.le
    _ = _ := (sq _).symm

theorem bound_along : |along a b y| ≤ 5/y^4 := by
  have hp := den_pos a b hy
  have ha := horizontal_le a b y
  have hv := vertical_le a b y
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ 1/den a b y^2 by positivity),
    abs_of_nonneg (show 0 ≤ 4*a^2/den a b y^3 by positivity)]
  calc
    _ ≤ 1/y^4 + 4/y^4 := by
      apply add_le_add
      · rw [show y^4 = (y^2)^2 by ring]
        gcongr
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          _ = 4 * (a^2 * (y^2)^2) := by ring
          _ ≤ 4 * (den a b y * den a b y ^ 2) := by gcongr
          _ = _ := by ring
    _ = _ := by ring

omit hy in
theorem lift_side (y : ℝ) : y * liftRate a b y = side a b y := by
  rw [liftRate, side]
  ring

theorem bound_lift : |liftRate a b y| ≤ 4/y^4 := by
  have h := bound_side a b hy
  rw [← lift_side, abs_mul, abs_of_pos hy] at h
  exact le_of_mul_le_mul_left (h.trans_eq (show 4 / y^3 = y * (4/y^4) by field_simp)) hy

omit hy in
theorem control_wind : Control wind :=
  Control.of_rate (by norm_num : (0:ℝ) ≤ 1) 3 bound_wind (by intros; unfold wind den; fun_prop)

omit hy in
theorem control_along : Control along :=
  Control.of_rate (by norm_num : (0:ℝ) ≤ 5) 4 bound_along (by intros; unfold along den; fun_prop)

omit hy in
theorem control_lift : Control liftRate :=
  Control.of_rate (by norm_num : (0:ℝ) ≤ 4) 4 bound_lift (by intros; unfold liftRate den; fun_prop)

end
end Theory.Droplet
