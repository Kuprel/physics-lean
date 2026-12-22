import math.CornerSlope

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

abbrev Hessian := ℂ →L[ℝ] Gradient

def radial (H : Hessian) := (H 1 1 + H Complex.I Complex.I)/4

def anisotropy (H : Hessian) : Gradient :=
  ((H 1 1 - H Complex.I Complex.I)/4) • Complex.reCLM +
    ((H 1 Complex.I + H Complex.I 1)/4) • Complex.imCLM

def quadratic (H : Hessian) (z : ℂ) := H z z / 2

def curvature (H : Hessian) := radial H - size (anisotropy H)/2

theorem expand (H : Hessian) (z : ℂ) :
    quadratic H z = radial H * ‖z‖^2 + anisotropy H (z^2) := by
  have a : H z = z.re • H 1 + z.im • H Complex.I := by
    have b : z.re • (1:ℂ) + z.im • Complex.I = z := by apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [← b,map_add,map_smul,map_smul]
  rw [quadratic,a,add_apply,smul_apply,
    smul_apply,components (H 1) z,components (H Complex.I) z,
    radial,Complex.sq_norm,Complex.normSq_apply,anisotropy]
  simp only [add_apply,smul_apply,smul_eq_mul,
    Complex.reCLM_apply,Complex.imCLM_apply,sq,Complex.mul_re,Complex.mul_im]
  ring

end
end Theory.SelfDualCorner
