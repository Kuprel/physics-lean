import math.BMNSphereChart
import Mathlib.Tactic.Linarith

/-!
# Solving the two uniform gauge constraints
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open Real
open scoped RealInnerProductSpace

/-- u, v, w and c are the contractions y², p², y'² and p ⋅ y'. -/
structure Data where
  u : ℝ
  v : ℝ
  w : ℝ
  c : ℝ

def data (y p s : Transverse) : Data := ⟨‖y‖^2,‖p‖^2,‖s‖^2,⟪p,s⟫⟩
def Data.rescale (D : Data) (z : ℝ) : Data := ⟨z*D.u,D.v/z,z*D.w,D.c⟩

theorem canonical (y p s : Transverse) {J : ℝ} (h : 0 < J) :
    data ((√J)⁻¹ • y) (√J • p) ((√J)⁻¹ • s) = (data y p s).rescale (1/J) := by
  simp only [data,Data.rescale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
    sq_sqrt h.le,real_inner_smul_left,real_inner_smul_right]
  have a := sqrt_pos.mpr h
  congr 1 <;> field_simp

/-- Inputs are the bosonic string constraints in global time gauge t=τ,
uniform angular momentum density J and no transverse AdS excitation.
d is the spatial derivative of the azimuthal angle. E is the energy density. -/
structure Constraints (D : Data) (J lam d E : ℝ) : Prop where
  patch : D.u < 4
  future : 0 ≤ E
  momentum : J*d + D.c = 0
  energy : E^2 = J^2/azimuth D.u + D.v/spatial D.u +
    lam*(azimuth D.u*d^2 + spatial D.u*D.w)

def ratioSq (D : Data) (g z : ℝ) :=
  1/azimuth (z*D.u) + z*D.v/spatial (z*D.u) +
  g*(azimuth (z*D.u)*(z*D.c)^2 + spatial (z*D.u)*(z*D.w))

theorem reduced {D : Data} {J g d E : ℝ} (hJ : 0 < J)
    (c : Constraints (D.rescale (1/J)) J (g*J^2) d E) :
    d = -(D.c/J) ∧ E/J = √(ratioSq D g (1/J)) ∧ (E/J)^2 = ratioSq D g (1/J) := by
  have p := c.momentum
  change J*d + D.c = 0 at p
  have a : d = -(D.c/J) := by field_simp; linarith
  refine ⟨a,?_⟩
  have b : (E/J)^2 = ratioSq D g (1/J) := by
    rw [div_pow,c.energy,a]
    simp only [ratioSq,Data.rescale,neg_sq]
    generalize azimuth (1/J*D.u) = A
    generalize spatial (1/J*D.u) = B
    simp only [div_eq_mul_inv,inv_inv,one_mul]
    field_simp
  refine ⟨?_,b⟩
  rw [← b,sqrt_sq (div_nonneg c.future hJ.le)]

end
end Theory.PlaneWave.Sphere
