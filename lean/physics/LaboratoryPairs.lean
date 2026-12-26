import math.LaboratoryPairs
import math.PairProbes
import physics.CalibratedPair

namespace Theory.LaboratoryPairs
noncomputable section
open Set StateCount Laboratory Reconstruction Products TestCones JointProducts
open Postselection Axioms
open scoped TensorProduct

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
  (D : Dynamics L) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)

local notation "A" => (L.tests a)
local notation "B" => (L.tests b)
local notation "P" => (T a b ha hb)

variable {ha hb} (u : Units L ha hb)

theorem independent : A9 (experiment D u) := by
  intro x y
  obtain ⟨z,hz,eq⟩ := Laboratory.independent L a b ha hb _ x.property.1 _ y.property.1
  have ix : (A).total x.val = 1 := x.property.2
  have iy : (B).total y.val = 1 := y.property.2
  have norm : (L.tests (a*b)).total z = 1 := by
    rw [← u.total,eq,slice_product,ix,one_smul,iy]
  refine ⟨⟨z,hz,norm⟩,Subtype.ext ?_,Subtype.ext ?_⟩
  · change slice (TensorProduct.comm ℝ _ _ ((P).table z)) (B).total = x.val
    rw [eq,TensorProduct.comm_tmul,slice_product,iy,one_smul]
  · change slice ((P).table z) (A).total = y.val
    rw [eq,slice_product,ix,one_smul]

theorem condition : ConditionalStates (experiment D u) := by
  intro z e
  have keep := L.left a b ha hb z.val z.property.1
  constructor
  · intro pos
    obtain ⟨x,hx,eq⟩ := keep _ e.property (by rw [marginal D u z]; exact pos)
    refine ⟨⟨x,hx⟩,fun f => ?_⟩
    have h := eq _ f.property
    rw [marginal D u z] at h
    exact ((div_eq_iff (ne_of_gt pos)).mp h).trans (mul_comm _ _)
  · intro lt
    have pos : 0 < 1 - e.val (left D u z).val := sub_pos.mpr lt
    have mass : (B).total (slice ((P).table z.val) ((A).total - e.val)) =
        1 - e.val (left D u z).val := by
      rw [map_sub,map_sub,u.total,show (L.tests (a*b)).total z.val = 1 from z.property.2,
        marginal D u z]
    obtain ⟨x,hx,eq⟩ := keep _ ((A).complement _ e.property) (mass.symm ▸ pos)
    refine ⟨⟨x,hx⟩,fun f => ?_⟩
    have h := eq _ f.property
    rw [mass,map_sub,map_sub] at h
    exact ((div_eq_iff pos.ne').mp h).trans (mul_comm _ _)

theorem tomography : A11 (experiment D u) := by
  intro z w _ _ eq
  apply Subtype.ext
  apply (P).separates z.property.1 w.property.1
  apply slice_ext
  apply LinearMap.ext_on (Apart.span_tests _ (A).separates)
  intro e he
  apply recognized (B)
  intro f hf
  exact congrFun (congrFun eq ⟨e,he⟩) ⟨f,hf⟩

theorem reverse_condition : ConditionalStates (WeightedTables.swap (experiment D u)) := by
  intro z f
  let t := (P).table z.val
  let r := (JointProducts.swap (P)).table z.val
  have keep := L.right a b ha hb z.val z.property.1
  have mass : (A).total (slice r f.val) = f.val (right D u z).val :=
    (read_swap t _ _).symm
  constructor
  · intro pos
    obtain ⟨x,hx,eq⟩ := keep _ f.property (by rw [mass]; exact pos)
    refine ⟨⟨x,hx⟩,fun e => ?_⟩
    have h := eq _ e.property
    rw [mass] at h
    exact (read_swap t e.val f.val).trans
      (((div_eq_iff (ne_of_gt pos)).mp h).trans (mul_comm _ _))
  · intro lt
    have pos : 0 < 1 - f.val (right D u z).val := sub_pos.mpr lt
    have rest : (A).total (slice r ((B).total - f.val)) = 1 - f.val (right D u z).val := by
      rw [map_sub,map_sub,mass,show (A).total (slice r (B).total) = 1 from (left D u z).property.2]
    obtain ⟨x,hx,eq⟩ := keep _ ((B).complement _ f.property) (rest.symm ▸ pos)
    refine ⟨⟨x,hx⟩,fun e => ?_⟩
    have h := eq _ e.property
    rw [rest,map_sub,map_sub] at h
    change e.val (slice r (B).total) - f.val (slice t e.val) = _
    rw [read_swap t e.val f.val]
    exact ((div_eq_iff pos.ne').mp h).trans (mul_comm _ _)

/-- In the concrete example the bit cone is closed. A finite list
can be selected from the actual tests themselves. -/
theorem reference (closed : Apart.ClosedCone (F b))
    (two : Nontrivial (observed D b).states) :
    ∃ (n : ℕ) (p : Fin n → (observed D b).effects),
      BitCoordinates (experiment D u) p ∧ A6 (experiment D u) p := by
  let W := Module.Dual ℝ (F b).Space
  let q := Module.Basis.ofSpan (Apart.span_tests _ (B).separates).ge
  let p := q.reindex (q.indexEquiv (Module.finBasis ℝ W))
  have allowed (i) : p i ∈ (observed D b).effects := by
    unfold p
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset (Apart.span_tests _ (B).separates).ge (mem_range_self _)
  let tests (i) : (observed D b).effects := ⟨p i,allowed i⟩
  refine ⟨_,tests,⟨?_,two⟩,?_⟩
  · intro x y eq
    apply Subtype.ext
    apply (Module.evalEquiv ℝ _).injective
    apply LinearMap.ext_on p.span_eq
    rintro _ ⟨i,rfl⟩
    exact congrFun eq i
  · let c := Apart.coords (F b).Space
    let r := (LinearMap.pi (⇑p)).comp c.symm.toLinearMap
    have compact := ((B).compact closed).image r.continuous_of_finiteDimensional
    have same : r '' (⇑c '' Apart.base (B).weight) =
        range (StateFromTests.coords (experiment D u) tests) := by
      rw [image_image]
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hx⟩,by simp only [r,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply]; rfl⟩
      · rintro ⟨x,rfl⟩
        exact ⟨x.val,x.property,by simp only [r,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply]; rfl⟩
    exact (same ▸ compact : IsCompact (range (StateFromTests.coords (experiment D u) tests))).isClosed.isSeqClosed
end
end Theory.LaboratoryPairs
