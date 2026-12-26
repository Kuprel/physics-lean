import math.PureReachability

/-!
# Pure-state reachability in faithful affine coordinates

A laboratory is represented on its state span. A chart need only
separate physical states, and its target is reduced to their affine
span. We construct its affine inverse on states, transport every
realized control, and recover continuous paths in the operator norm.
-/
namespace Theory.AffineControlCharts
noncomputable section
open Set Filter Topology Symmetries ModelOperations

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A possible kernel transverse to the preparation set does not
obstruct decoding. A relative interior point detects every direction
in the affine span by moving a sufficiently small positive distance. -/
theorem decoder [FiniteDimensional ℝ V] {S : Set V} (mix : Convex ℝ S)
    (a : V →ᵃ[ℝ] W) (faithful : InjOn a S) :
    ∃ r : W →ᵃ[ℝ] V, LeftInvOn r a S := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨0,by simp [h,LeftInvOn]⟩
  have interior := h.intrinsicInterior mix
  rw [intrinsicInterior,image_nonempty] at interior
  obtain ⟨o,ho⟩ := interior
  let A := affineSpan ℝ S
  let _ : Nonempty A := ⟨o⟩
  let D := A.direction
  let L := a.linear.comp D.subtype
  have hz : (o : V) ∈ S := (show o ∈ (Subtype.val ⁻¹' S : Set A) from interior_subset ho)
  have ker : LinearMap.ker L = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro d hd
    let f := fun t : ℝ => t • d +ᵥ o
    have hc : Continuous f := by unfold f; fun_prop
    have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), (f t).val ∈ S := by
      have eq : f 0 = o := by simp [f]
      have H : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 o) :=
        eq ▸ (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
      exact H.eventually (mem_interior_iff_mem_nhds.mp ho)
    obtain ⟨t,ht,ht'⟩ := (hm.and self_mem_nhdsWithin).exists
    have hEq : a (f t).val = a o := by
      change a (t • d.val +ᵥ (o : V)) = _
      rw [AffineMap.map_vadd,map_smul,show a.linear d.val = 0 from hd,smul_zero,zero_vadd]
    have hs : t • d.val = 0 := add_right_cancel
      (show t • d.val + o.val = 0 + o.val by rw [zero_add]; exact faithful ht hz hEq)
    exact Subtype.ext ((smul_eq_zero.mp hs).resolve_left (ne_of_gt ht'))
  let R := D.subtype.comp L.leftInverse
  let shift := (LinearMap.id : W →ₗ[ℝ] W).toAffineMap - AffineMap.const ℝ W (a o)
  refine ⟨R.toAffineMap.comp shift + AffineMap.const ℝ W o.val,?_⟩
  intro x hx
  let d : D := ⟨x -ᵥ o.val,AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ S hx) o.property⟩
  have hd : a x - a o = L d := (a.linear_apply_vsub x o).symm
  change (L.leftInverse (a x - a o)).val + o.val = x
  rw [hd,LinearMap.leftInverse_apply_of_inj ker]
  exact sub_add_cancel x o.val

variable {G I : Type*} [Group G] {O : Operations V} {ρ : G →* (V →L[ℝ] V)} {K : Set W}

namespace Chart
variable [FiniteDimensional ℝ W]

theorem evaluate (y : W) : Continuous fun f : Symmetry K => f.val y := by
  have h := (symmetry_chart_embedding K).continuous
  have d (f : Symmetry K) :
      f.val y = (chart f.val).1 y + (chart f.val).2 :=
    congrFun f.val.toAffineMap.decomp y
  simp_rw [d]
  exact (h.fst.clm_apply continuous_const).add h.snd
end Chart
end
end Theory.AffineControlCharts
