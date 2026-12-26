import Mathlib
import math.Irreducible

/-!
# The unit hyperboloid in signature (2,2) and real determinant-one matrices
-/
namespace Theory.AdSGlobal
open Matrix
open scoped Matrix.Norms.Operator Topology
noncomputable section

abbrev Four := Fin 4 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev SL := SpecialLinearGroup (Fin 2) ℝ
abbrev Alg := ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)

def form (x : Four) := -(x 0)^2 - (x 1)^2 + (x 2)^2 + (x 3)^2

def coords : Four ≃ₗ[ℝ] Mat where
  toFun x := !![x 0+x 2,x 3+x 1; x 3-x 1,x 0-x 2]
  invFun m := ![(m 0 0 + m 1 1)/2,(m 0 1 - m 1 0)/2,
    (m 0 0 - m 1 1)/2,(m 0 1 + m 1 0)/2]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' k x := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv m := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem det_coords (x : Four) : (coords x).det = -form x := by
  simp [coords,form,det_fin_two]
  ring

abbrev AdS := {x : Four // form x = -1}

def identify : AdS ≃ₜ SL where
  toFun x := ⟨coords x.1,by rw [det_coords,x.2,neg_neg]⟩
  invFun m := ⟨coords.symm m.1,by
    have h := det_coords (coords.symm m.1)
    rw [coords.apply_symm_apply,m.2] at h
    linarith⟩
  left_inv x := Subtype.ext (coords.symm_apply_apply x.1)
  right_inv m := Subtype.ext (coords.apply_symm_apply m.1)
  continuous_toFun := continuous_induced_rng.mpr
    (coords.toContinuousLinearEquiv.continuous.comp continuous_subtypeVal)
  continuous_invFun := continuous_induced_rng.mpr
    (coords.symm.toContinuousLinearEquiv.continuous.comp continuous_subtypeVal)

/-- The ambient linear action restricts to the hyperboloid and preserves the induced metric. -/
def ambient (g h : SL) : Four →ₗ[ℝ] Four where
  toFun x := coords.symm (g.1 * coords x * (h⁻¹).1)
  map_add' x y := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' t x := by simp

theorem isometry (g h : SL) (x : Four) : form (ambient g h x) = form x := by
  apply neg_injective
  rw [← det_coords,← det_coords]
  change (coords (coords.symm _)).det = _
  rw [coords.apply_symm_apply,det_mul,det_mul,g.2,(h⁻¹).2,one_mul,mul_one]

theorem polarization (g h : SL) (x y : Four) :
    form (ambient g h x + ambient g h y) - form (ambient g h x) - form (ambient g h y) =
    form (x+y) - form x - form y := by
  rw [← map_add,isometry,isometry,isometry]

theorem identify_action (g h : SL) (x : AdS) :
    identify ⟨ambient g h x.val,(isometry g h x).trans x.2⟩ =
      g * identify x * h⁻¹ :=
  Subtype.ext (coords.apply_symm_apply _)


end
end Theory.AdSGlobal
