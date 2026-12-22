import math.CornerQuadratic
import physics.CornerSlope

/-!
# Quadratic variations at the order-three corner

A real quadratic form on the complex plane splits into its radial part
and a linear form on z². Squaring interchanges the two nontrivial
rotations of the order-three orbit. Thus the linear minimum estimate
also controls the largest possible quadratic minimum on an orbit.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSCharges

theorem square_rotated (z : ℂ) : (rotate z)^2 = rotate (rotate (z^2)) := by
  unfold rotate
  ring

theorem square_twice (z : ℂ) : (rotate (rotate z))^2 = rotate (z^2) := by
  rw [square_rotated,square_rotated,cycle]

theorem quadratic_sum (H : Hessian) (z : ℂ) :
    quadratic H z + quadratic H (rotate z) + quadratic H (rotate (rotate z)) =
      3 * radial H * ‖z‖^2 := by
  simp only [expand,rotation_norm,square_rotated,cycle]
  linear_combination linear_sum (anisotropy H) (z^2)

theorem quadratic_min (H : Hessian) (z : ℂ) :
    quadratic H z ≤ curvature H * ‖z‖^2 ∨
    quadratic H (rotate z) ≤ curvature H * ‖z‖^2 ∨
    quadratic H (rotate (rotate z)) ≤ curvature H * ‖z‖^2 := by
  have h := least_slope (anisotropy H) (z^2)
  rw [norm_pow] at h
  rw [expand,expand,expand,rotation_norm,rotation_norm,rotation_norm,square_twice,
    square_rotated,curvature]
  rcases h with e|e|e
  · left; linarith only [e]
  · right; right; linarith only [e]
  right; left; linarith only [e]

theorem invariant_quadratic (H : Hessian)
    (a : ∀ z, quadratic H (rotate z) = quadratic H z) (z : ℂ) :
    quadratic H z = radial H * ‖z‖^2 := by
  have h := quadratic_sum H z
  rw [a (rotate z),a z] at h
  linarith only [h]

end
end Theory.SelfDualCorner
