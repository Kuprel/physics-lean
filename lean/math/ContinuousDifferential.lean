import math.ContinuousDerivative

/-!
# The little-group Lie algebra on a common domain
-/
namespace Theory.ContinuousGenerators
open MeasureTheory Filter SpinLittle ContinuousSpin PauliLubanski Matrix
open scoped ContinuousSpin ComplexConjugate Topology InnerProductSpace
noncomputable section
open CircleWeight LightModes
open Complex (I)

open scoped Matrix.Norms.Operator

def differential (r : ℝ) (s : Bool) : Differential (Module.End ℂ core) where
  toFun X := generator r s (-(X 0 1)) (-(X 0 2)) (X 2 1)
  map_add' X Y := by
    apply on_basis
    intro k
    simp only [Matrix.add_apply,LinearMap.add_apply,generator_mode,responseMode,up,downCoeff]
    push_cast
    module
  map_smul' d X := by
    apply on_basis
    intro k
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,LinearMap.smul_apply,
      generator_mode,responseMode,up,downCoeff]
    have e (v : core) : d • v = (d:ℂ) • v := (IsScalarTower.algebraMap_smul ℂ d v).symm
    rw [e]
    push_cast
    module

theorem coordinates (r : ℝ) (s : Bool) (a b c : ℝ) :
    differential r s (tangent a b c) = generator r s a b c := by
  change generator r s _ _ _ = _
  simp [tangent,A,B,Jz,Jx,Jy,Kx,Ky,lie]

theorem actual (r : ℝ) (s : Bool) {X : Mat} (hx : Stabilizes ray X) :
    ∃ γ : ℝ → Light, γ 0 = 1 ∧
      HasDerivAt (fun t => Helicity.mat (down (γ t))) X 0 ∧
      ∀ x : core, HasDerivAt (fun t => D r s (γ t) x) (-I • (differential r s X x : Fiber)) 0 := by
  rw [decompose hx,coordinates]
  exact ⟨_,path_zero _ _ _,projected_rate _ _ _,generator_rate _ _ _ _ _⟩

theorem tangent_bracket (a b c d e f : ℝ) :
    tangent a b c * tangent d e f - tangent d e f * tangent a b c =
      tangent (b*f-c*e) (c*d-a*f) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tangent,A,B,Jz,Jx,Jy,Kx,Ky,lie] <;> ring

set_option maxHeartbeats 850000 in
theorem generator_bracket (r : ℝ) (s : Bool) (a b c d e f : ℝ) :
    generator r s a b c * generator r s d e f - generator r s d e f * generator r s a b c =
      I • generator r s (b*f-c*e) (c*d-a*f) 0 := by
  apply on_basis
  intro k
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,generator_mode,
    responseMode,map_add,map_smul,add_sub_cancel_right,sub_add_cancel]
  unfold up downCoeff weight
  push_cast
  match_scalars <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem represents (r : ℝ) (s : Bool) : Represents ray (differential r s) := by
  intro X Y hX hY
  rw [decompose hX,decompose hY,tangent_bracket,coordinates,coordinates,coordinates]
  exact generator_bracket _ _ _ _ _ _ _ _


end
end Theory.ContinuousGenerators
