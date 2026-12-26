import math.PairExtensions
import math.LocalTableActions
import math.ReconstructionInputs

/-!
# Observable pair controls in a measured chart

All available affine changes fix the center once the local rotations
are present. Taking linear parts therefore loses no action, and the path condition
applies directly to the operator image of the measured pair group.
-/
namespace Theory.PairOperators
noncomputable section
open Set StateCount PairTables PairFromModel ThreeDimensions TwoBits PairCenter
open QubitFromModel Reconstruction
open scoped Matrix.Norms.Elementwise

/-- Operators of the actual pair group in the chosen coordinates. -/
def linear (D : Changes) : D →* (Pair 2 →L[ℝ] Pair 2) where
  toFun g := LinearMap.toContinuousLinearMap g.val.linear.toLinearMap
  map_one' := ContinuousLinearMap.ext fun _ => rfl
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => rfl

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [Group H]
    {ρ : G →* (V →L[ℝ] V)} {S : Set V} {F : ℕ → StateCount.System}
    (M : Model ρ S F H) {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)} (hk : Coordinates M K)

include hk in
theorem centered (g : M.changes K) : g.val 0 = 0 := by
  have hs := SphereThree.rotationsThree_subset hk.group
  have h := symmetry_fixes_zero (pairStates_convex M.chart M.table K)
    hk.prepared (weight_nonneg_of_products hk.products) (by
      intro A ha B hb
      obtain ⟨T,hT,eq⟩ := hk.local_mem A (hs ha) B (hs hb)
      exact ⟨T,pairGroup_preserves _ _ _ _ _ hT,eq⟩)
  exact h ⟨g.val,preserves_closure (pairGroup_preserves _ _ _ _ _ g.property)⟩

include hk in
theorem evaluation (g : M.changes K) (x : Pair 2) : linear (M.changes K) g x = g.val x := by
  have eq : g.val.linear (x - 0) = g.val x - g.val 0 :=
    g.val.toAffineMap.linear_apply_vsub x 0
  rw [centered M hk g,sub_zero,sub_zero] at eq
  exact eq
end
end Theory.PairOperators
