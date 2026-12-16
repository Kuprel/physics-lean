import FromAxioms.SectorPaths
import FromAxioms.PairExtensions
import FromAxioms.LocalTableActions
import FromAxioms.ReconstructionInputs

/-!
# Observable pair controls in a measured chart

All available affine changes fix the center once the local rotations
are present. Taking linear parts therefore loses no action, and A11
applies directly to the operator image of the measured pair group.
-/
namespace FromAxioms.PairOperators
noncomputable section
open Set StateCount PairTables PairFromModel ThreeDimensions TwoBits PairCenter
open QubitFromModel SourceNode Laboratory Reconstruction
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
    g.val.toAffineMap.linearMap_vsub x 0
  rw [centered M hk g,sub_zero,sub_zero] at eq
  exact eq

include hk in
theorem paths {I : Type*} (label : Pair 2 → I)
    (a11 : A11 (linear (M.changes K)) (M.states K) label) : QuantumLinks.PairPaths (M.states K) (M.changes K) := by
  apply SectorPaths.pair_paths _ label a11
  intro g
  have eq : (PureReachability.equiv (linear (M.changes K))
      ⟨_,mem_range_self g⟩).toAffineEquiv = g.val :=
    AffineEquiv.ext (evaluation M hk g)
  exact (congrArg (fun a => a ∈ M.changes K) eq).mpr g.property

section Physical
variable {T : Tomography F} {L : Labs T} (D : Dynamics L)
  (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty)
  (A : PairAction C (Laboratory.pair L) H)

/-- Both directions refer to the same measured transformations. -/
def Realizes : Prop :=
  ∀ f : Module.End ℝ (F 4).Space,
    f ∈ (observed D 4).changes ↔ ∃ k, ∀ z, A.act k z = f z

omit [TopologicalSpace G] [FiniteDimensional ℝ V] in
theorem locality (first : LocalTableActions.First (tables L) (observed D))
    (right : LocalTableActions.RightIdle (tables L) (observed D))
    (bit : ∀ g, liftChange C hi ρ g ∈ (observed D 2).changes)
    (physical : Realizes D C A) : LocalChanges C (Laboratory.pair L) hi A ρ :=
  LocalTableActions.local_changes (tables L) (observed D) C hi A ρ first right bit
    (fun f hf => (physical f).mp hf)

theorem presentation (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) (physical : Realizes D C A)
    (base : (observed D 4).states = normalized C (Laboratory.pair L))
    (center : ∀ g : pairGroup C (Laboratory.pair L) K hi A,
      linear (pairGroup C (Laboratory.pair L) K hi A) g = ⇑g.val) :
    PairExtensions.Presentation (observed D 4) (pairTriple C (Laboratory.pair L) K)
      (linearMaps (pairGroup C (Laboratory.pair L) K hi A)) := by
  refine ⟨by rw [base]; exact pairTriple_injOn _ _ _,?_,?_⟩
  · rintro f ⟨_,⟨g,rfl⟩,eq⟩
    refine ⟨(A.act g).toLinearMap,(physical _).mpr ⟨g,fun _ => rfl⟩,?_⟩
    intro x hx
    rw [base] at hx
    exact (congrFun eq _).symm.trans (onTriples_apply C _ K hi A g hx.2)
  · intro f hf
    obtain ⟨k,hk⟩ := (physical _).mp hf
    let g : pairGroup C (Laboratory.pair L) K hi A := ⟨_,k,rfl⟩
    refine ⟨(linear _ g).toLinearMap,⟨g.val,g.property,(center g).symm⟩,?_⟩
    intro x hx
    rw [base] at hx
    rw [← hk x]
    exact (congrFun (center g) _).trans (onTriples_apply C _ K hi A k hx.2)

end Physical
end
end FromAxioms.PairOperators
