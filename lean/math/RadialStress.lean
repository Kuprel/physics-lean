import math.WilsonRemainderRate

/-!
# A uniform bound for all spatial displacements of the energy pair

The radial identities give log convexity even before taking any
large-time limit. Completing the square in the angular formula
then bounds the largest possible spatial loss by 5/3 times the
centered axial value. This bound is uniform in the displacement.
-/
namespace Theory.RadialStress
noncomputable section
set_option autoImplicit false
open Filter Topology Set WilsonInvariant WilsonInvariant.Data

variable (A : Data) {t : ℝ}

def determinant (t : ℝ) := t^7*(A.Y t*A.second t - A.X t^2)

theorem derivative (p : 0 < t) :
    HasDerivAt (determinant A) (A.wronskian t - 7*t^5*A.Y t*A.X t) t := by
  have h := ((hasDerivAt_id' t).pow 7).mul
    (((A.dy t p).mul (A.d_second p)).sub ((A.dx t p).pow 2))
  apply h.congr_deriv
  simp only [wronskian,third,second,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply]
  field_simp
  ring

theorem decreasing : AntitoneOn (determinant A) (Ioi 0) :=
  WilsonRadial.decreasing (fun _ p => derivative A p) fun r p =>
    sub_nonpos.mpr ((A.wronskian_sign p).trans (mul_nonneg
      (mul_nonneg (by positivity) (A.pos _ p).le) (A.down _ p)))

theorem log_convex (p : 0 < t) : A.X t ^ 2 ≤ A.Y t * A.second t := by
  suffices 0 ≤ determinant A t from sub_nonneg.mp (nonneg_of_mul_nonneg_right this
    (show 0 < t^7 by positivity))
  have m := (A.x_zero_limit.const_mul (t^7*A.X t)).neg
  rw [mul_zero,neg_zero] at m
  apply le_of_tendsto m
  filter_upwards [eventually_ge_atTop t] with r e
  have q := p.trans_le e
  apply le_trans _ (decreasing A p q e)
  have z := mul_le_mul_of_nonneg_right (weighted A.dx A.subharmonic p q e) (A.down r q)
  unfold determinant
  linarith only [z,mul_nonneg (show 0 ≤ r^7 by positivity)
    (mul_nonneg (A.pos _ q).le (A.curvature_nonneg q))]

theorem slope_anti : AntitoneOn (fun r => A.X r / A.Y r) (Ioi 0) := by
  refine WilsonRadial.decreasing
    (d := fun r => (-A.second r*A.Y r - A.X r*(-A.X r)) / (A.Y r)^2)
    (fun r p => (A.dx r p).div (A.dy r p) (A.pos r p).ne') ?_
  intro r p
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [log_convex A p]) (sq_nonneg _)

theorem square_bound (p : 0 < t) :
    A.radialQ t ^ 2 ≤ A.Y t * A.radialU t := by
  rw [radialU,radialQ,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((log_convex A p).trans
    (mul_le_mul_of_nonneg_left (A.radialK_bounds p).1 (A.pos _ p).le)) (sq_nonneg _)

theorem angular_floor (p : 0 < t) (s : ℝ) :
    -(2/3)*A.Y (radius t s) ≤ A.response t s := by
  let r := radius t s
  have q : 0 < r := radius_pos p s
  rw [A.profile_raw p]
  apply le_of_mul_le_mul_left _ (A.pos r q)
  have h := mul_le_mul_of_nonneg_left (square_bound A q) (show 0 ≤ s^4 by positivity)
  change A.Y r * (-(2/3)*A.Y r) ≤ A.Y r*(A.Y r-2/3*s^2*A.radialQ r+s^4/15*A.radialU r)
  linarith only [h,sq_nonneg (5*A.Y r - s^2*A.radialQ r)]

theorem loss_cap (p : 0 < t) (s : ℝ) :
    A.Y t - A.response t s ≤ 5/3 * A.Y t := by
  have y : AntitoneOn A.Y (Ioi 0) :=
    WilsonRadial.decreasing (d := fun r => -A.X r) A.dy
      (fun r q => neg_nonpos.mpr (A.down _ q))
  linarith only [angular_floor A p s,y p (radius_pos p s) (radius_left p s)]

end
end Theory.RadialStress
