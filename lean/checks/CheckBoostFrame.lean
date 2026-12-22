import CheckMatchedValues
import math.BoostDeterminant
import math.BoostCone

/-!
# One-axis boosts in the physical Wightman action

Standard proper Lorentz transformations give actual unitary operators
on the reconstructed Hilbert space by the coordinate homeomorphism.
-/
namespace WilsonPublicCheck.Motion
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open BoostAxis

theorem square_eq (x : Spacetime) : minkowskiSquare x = square x := by
  rw [minkowskiSquare,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
  simp only [spatial,Real.norm_eq_abs,sq_abs]
  rfl

theorem cone_iff (x : Spacetime) : x ∈ forwardCone ↔ future x := by
  change ‖spatial x‖ ≤ time x ↔ 0 ≤ square x ∧ 0 ≤ time x
  rw [← square_eq,minkowskiSquare,sub_nonneg]
  constructor
  · intro h
    exact ⟨pow_le_pow_left₀ (norm_nonneg _) h _,(norm_nonneg _).trans h⟩
  rintro ⟨a,b⟩
  exact (sq_le_sq₀ (norm_nonneg _) b).mp a

def lorentz (s : ℝ) : ProperLorentz :=
  ⟨BoostAxis.unit s,BoostAxis.det s,fun x => by
    rw [square_eq,square_eq]
    exact invariant s x,fun x => by
    rw [cone_iff,cone_iff]
    exact future_iff s x⟩

theorem continuous_lorentz : Continuous lorentz :=
  continuous_unit.subtype_mk _

def move (T : Hierarchy C) (s : ℝ) :=
  T.theory.poincare.coordinates.symm (lorentz s,0)

theorem continuous_move (T : Hierarchy C) : Continuous (move T) :=
  T.theory.poincare.coordinates.symm.continuous.comp
    (continuous_lorentz.prodMk continuous_const)

theorem move_zero (T : Hierarchy C) : move T 0 = 1 := by
  apply T.theory.poincare.coordinates.injective
  rw [move,Homeomorph.apply_symm_apply]
  apply Prod.ext
  · apply Subtype.ext
    rw [T.theory.poincare.identityCoordinates.1]
    exact Units.ext B_zero
  exact T.theory.poincare.identityCoordinates.2.symm

def U (T : Hierarchy C) (s : ℝ) := T.theory.poincare.onStates (move T s)

theorem U_zero (T : Hierarchy C) : U T 0 = ContinuousLinearMap.id ℂ _ := by
  rw [U,move_zero,T.theory.poincare.identity]

theorem continuous_U (T : Hierarchy C) (v : T.H.carrier) :
    Continuous (fun s => U T s v) :=
  (T.theory.poincare.stronglyContinuous v).comp (continuous_move T)

theorem inner_U (T : Hierarchy C) (s : ℝ) (v w : T.H.carrier) :
    ⟪U T s v,U T s w⟫_ℂ = ⟪v,w⟫_ℂ := by
  let A : T.H.carrier →ₗᵢ[ℂ] T.H.carrier :=
    ⟨(U T s).toLinearMap,T.theory.poincare.unitary (move T s)⟩
  exact A.inner_map_map v w

end
end WilsonPublicCheck.Motion

#print axioms WilsonPublicCheck.Motion.square_eq
#print axioms WilsonPublicCheck.Motion.cone_iff
#print axioms WilsonPublicCheck.Motion.lorentz
#print axioms WilsonPublicCheck.Motion.continuous_lorentz
#print axioms WilsonPublicCheck.Motion.move
#print axioms WilsonPublicCheck.Motion.continuous_move
#print axioms WilsonPublicCheck.Motion.move_zero
#print axioms WilsonPublicCheck.Motion.U
#print axioms WilsonPublicCheck.Motion.U_zero
#print axioms WilsonPublicCheck.Motion.continuous_U
#print axioms WilsonPublicCheck.Motion.inner_U
