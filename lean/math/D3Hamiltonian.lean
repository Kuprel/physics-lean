import math.D3Geometry
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Canonical momenta and the D3 energy

Retain both angular velocities, including variations in the radius.
The physical branch has positive induced lapse. The energy identity
is multiplied through by the angular metric coefficient so it also
holds on the degenerate maximal orbit.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Real

def energy (N r v w : ℝ) := N*r^3 / √(lapseSq r v w)
def polar (N r v w : ℝ) := energy N r v w * v
def momentum (N r v w : ℝ) := energy N r v w * (1-r^2) * w + N*r^4

variable {N r v w : ℝ}

theorem polar_derivative (N : ℝ) (h : 0 < lapseSq r v w) :
    HasDerivAt (fun a => lagrangian N r a w) (polar N r v w) v := by
  have d : HasDerivAt (fun a => lapseSq r a w) (-2*v) v := by
    apply ((((hasDerivAt_id' v).pow 2).const_sub 1).sub_const ((1-r^2)*w^2)).congr_deriv
    norm_num
  apply ((((d.sqrt h.ne').const_mul (-(r^3))).add_const (r^4*w)).const_mul N).congr_deriv
  unfold polar energy
  ring

theorem angular_derivative (N : ℝ) (h : 0 < lapseSq r v w) :
    HasDerivAt (fun a => lagrangian N r v a) (momentum N r v w) w := by
  have e : HasDerivAt (fun a => lapseSq r v a) (-2*(1-r^2)*w) w := by
    apply ((((hasDerivAt_id' w).pow 2).const_mul (1-r^2)).const_sub (1-v^2)).congr_deriv
    push_cast
    ring
  apply ((((e.sqrt h.ne').const_mul (-(r^3))).add
    ((hasDerivAt_id' w).const_mul (r^4))).const_mul N).congr_deriv
  unfold momentum energy
  ring

theorem legendre (N : ℝ) (h : 0 < lapseSq r v w) :
    polar N r v w * v + momentum N r v w * w - lagrangian N r v w = energy N r v w := by
  have hp := sqrt_pos.mpr h
  unfold polar momentum energy lagrangian
  field_simp
  have a : lapseSq r v w = 1-v^2-(1-r^2)*w^2 := rfl
  linear_combination N*r^3 * (sq_sqrt h.le) + N*r^3 * a

theorem mass_shell (N : ℝ) (h : 0 < lapseSq r v w) :
    energy N r v w ^ 2 * lapseSq r v w = (N*r^3)^2 := by
  rw [energy,div_pow,sq_sqrt h.le,div_mul_cancel₀ _ h.ne']

theorem bogomolny (N : ℝ) (h : 0 < lapseSq r v w) :
    (1-r^2) * (energy N r v w ^ 2 - momentum N r v w ^ 2) =
      (1-r^2)*polar N r v w ^ 2 + r^2 * (momentum N r v w - N*r^2)^2 := by
  have e := mass_shell N h
  unfold lapseSq at e
  unfold momentum polar
  linear_combination (1-r^2) * e

end
end Theory.Giant
