import math.AdSCylinderStress
import math.BTZDevelopment
import math.AdSSymmetry
import math.AdSVacuumEnergy

/-!
# Developing the constant-stress solutions on the circle
-/
namespace Theory.AdSCylinder
open Theory.AdSBoundary Theory.AdSGravity Theory.BTZQuotient Real
open scoped ContDiff Topology Matrix.Norms.Operator
noncomputable section

open Matrix
open AdSGlobal (SL)

def constantData (a b : ℝ) : Profiles :=
  ⟨(⟨fun _ => a,contDiff_const⟩,⟨fun _ => b,contDiff_const⟩),fun _ => rfl,fun _ => rfl⟩

variable {L G M J : ℝ}

def constantSolution (hL : L ≠ 0) (a b : ℝ) : Global L :=
  (correspondenceOnCylinder hL).symm (constantData a b)

theorem at_constant (hL : L ≠ 0) (a b : ℝ) (z : Cylinder) :
    coefficients (constantSolution hL a b) z = ((a+b)/2,(a-b)/2) := by
  obtain ⟨⟨x,t,q⟩,rfl⟩ := AngularCover.onto z
  have h := waves hL (constantSolution hL a b) t q x
  simp only [constantSolution,Equiv.apply_symm_apply,constantData] at h
  change coefficients _ (Circle.exp x,t,q) = _
  unfold constantSolution constantData
  apply Prod.ext <;> dsimp <;> linarith

theorem constant_stress (hL : L ≠ 0) (a b : ℝ) (z : Boundary) :
    stressTensor (constantSolution hL a b) z =
      !![(a+b)/2,(a-b)/2;(a-b)/2,(a+b)/2] := by
  simp [stressTensor,atBoundary,at_constant hL]

theorem constant_unique (hL : L ≠ 0) (s : Global L) (P Q : ℝ)
    (h : ∀ z, stressTensor s z = !![P,Q;Q,P]) :
    s = constantSolution hL (P+Q) (P-Q) := by
  apply stress_injective hL
  funext z
  rw [h,constant_stress,show (P+Q+(P-Q))/2 = P by ring, show (P+Q-(P-Q))/2 = Q by ring]

/-- A constant Ward stress gives exactly the metric developed by the two
Hill systems. w is the derivative of the logarithmic radial coordinate. -/
theorem constant_pullback (hL : L ≠ 0) (a b t q x u w v : ℝ) :
    ![u,w,v] ⬝ᵥ (metricTensor (constantSolution hL a b) (Circle.exp x,t,q) *ᵥ ![u,w,v]) =
      L^2 * (-(velocity a b t (exp q) x u (exp q*w) v).det) := by
  rw [induced]
  simp [metricTensor,at_constant,bulk,AdSGravity.metric,BTZ.metric,Matrix.mulVec,
    dotProduct,Fin.sum_univ_three,line]
  ring

theorem charge_metric (hL : L ≠ 0) (G M J q t : ℝ) (x : Circle) :
    metricTensor (constantSolution hL (left L G M J) (right L G M J)) (x,t,q) =
    (Matrix.diagonal ![L,1,1])ᵀ *
      BTZ.metric (L⁻¹ ^ 2) (8*G*M) (4*G*J) (L*exp q) * Matrix.diagonal ![L,1,1] := by
  rw [AdSSymmetry.btz_dictionary L L⁻¹ G M J (exp q) (mul_inv_cancel₀ hL)]
  have e : (left L G M J + right L G M J)/2 = 2*G*M := by unfold left right; ring
  have f : (left L G M J - right L G M J)/2 = -(2*G*J*L⁻¹) := by unfold left right; ring
  simp [metricTensor,at_constant,e,f,bulk]

/-- Matching the stationary global hyperboloid fixes the two constant waves. -/
theorem global_charges (hL : 0 < L) (hG : 0 < G) (t r x : ℝ)
    (h : ∀ u v : ℝ, BTZ.normSq L G M J r ![u,0,v] =
      AdSVacuumEnergy.norm22 (AdSVacuumEnergy.tangent L t r x u 0 v)) :
    left L G M J = -1/4 ∧ right L G M J = -1/4 := by
  obtain ⟨rfl,rfl⟩ := (AdSVacuumEnergy.charges hL hG t r x M J).mp h
  simp only [left,right,mul_zero,zero_div,sub_zero,add_zero,and_self]
  field_simp
  ring

theorem global_stress (hL : 0 < L) (hG : 0 < G) (z : Boundary) :
    stressTensor (constantSolution hL.ne' (left L G (BTZ.thermalAdS G) 0)
      (right L G (BTZ.thermalAdS G) 0)) z = !![-1/4,0;0,-1/4] := by
  have k := global_charges (M := BTZ.thermalAdS G) (J := 0) hL hG 0 1 0
    ((AdSVacuumEnergy.charges hL hG 0 1 0 _ _).mpr ⟨rfl,rfl⟩)
  rw [k.1,k.2,constant_stress]
  norm_num

end
end Theory.AdSCylinder
