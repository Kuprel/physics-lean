import Mathlib
import math.Irreducible

/-!
# A scalar wave operator on a quadratic hypersurface

Project the ambient gradient onto the tangent hyperplane and take
the trace of its tangential derivative. This definition uses the
bilinear form, with no coordinate expression for the metric supplied.
-/

namespace Theory.EventGeometry.Quadric
noncomputable section
open Module LinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (B : LinearMap.BilinForm ℝ V) (L : ℝ) (x : V)

def proj : V →ₗ[ℝ] V := LinearMap.id + (L^2)⁻¹ • (B x).smulRight x

theorem proj_apply (v : V) : proj B L x v = v + (B x v / L^2) • x := by
  simp only [proj,LinearMap.add_apply,id_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,smul_smul,div_eq_inv_mul]

variable {B L x}

theorem normal (hL : 0 < L) (h : B x x = -L^2) : proj B L x x = 0 := by
  rw [proj_apply,h,neg_div,div_self (by positivity),neg_one_smul,add_neg_cancel]

theorem tangent (hL : 0 < L) (h : B x x = -L^2) (v : V) : B x (proj B L x v) = 0 := by
  rw [proj_apply,map_add,map_smul,smul_eq_mul,h]
  field_simp; ring

theorem fixes {v : V} (a : B x v = 0) : proj B L x v = v := by
  rw [proj_apply,a,zero_div,zero_smul,add_zero]

theorem project_twice (hL : 0 < L) (h : B x x = -L^2) (v : V) :
    proj B L x (proj B L x v) = proj B L x v := fixes (tangent hL h v)

variable [FiniteDimensional ℝ V]

theorem trace_proj (hL : 0 < L) (h : B x x = -L^2) :
    trace ℝ V (proj B L x) = (finrank ℝ V : ℝ) - 1 := by
  rw [proj,map_add,map_smul,trace_id,trace_smulRight,h,smul_eq_mul]
  field_simp; ring

omit [FiniteDimensional ℝ V] in
theorem self_adjoint (s : B.IsSymm) (L : ℝ) (x v w : V) :
    B (proj B L x v) w = B v (proj B L x w) := by
  rw [proj_apply,proj_apply,map_add,LinearMap.add_apply,map_add,map_smul,map_smul,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,s.eq v x]
  ring

variable (nd : B.Nondegenerate)

def gradient (L : ℝ) (f : V → ℝ) (x : V) :=
  proj B L x ((B.toDual nd).symm (fderiv ℝ f x).toLinearMap)

theorem gradient_pair (s : B.IsSymm) (L : ℝ) (f : V → ℝ) (x v : V) (hv : B x v = 0) :
    B (gradient nd L f x) v = fderiv ℝ f x v := by
  rw [gradient,self_adjoint s,fixes hv]
  exact DFunLike.congr_fun ((B.toDual nd).apply_symm_apply (fderiv ℝ f x).toLinearMap) v

def covariant (B : LinearMap.BilinForm ℝ V) (L : ℝ) (g : V → V) (x : V) :=
  (proj B L x).comp ((fderiv ℝ g x).toLinearMap.comp (proj B L x))

def wave (L : ℝ) (f : V → ℝ) (x : V) := trace ℝ V (covariant B L (gradient nd L f) x)

theorem trace_tangent {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (B : LinearMap.BilinForm ℝ V) (L : ℝ) (g : V → V) (x : V)
    (inc : W →ₗ[ℝ] V) (out : V →ₗ[ℝ] W) (p : inc.comp out = proj B L x)
    (hL : 0 < L) (h : B x x = -L^2) :
    trace ℝ V (covariant B L g x) =
    trace ℝ W (out.comp ((fderiv ℝ g x).toLinearMap.comp inc)) := by
  rw [covariant,LinearMap.trace_comp_comm']
  have e : (proj B L x).comp (proj B L x) = proj B L x := by
    ext v
    exact project_twice hL h v
  rw [LinearMap.comp_assoc,e,← p,← LinearMap.comp_assoc,LinearMap.trace_comp_comm']

end
end Theory.EventGeometry.Quadric
