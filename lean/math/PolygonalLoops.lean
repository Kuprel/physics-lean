import Mathlib
import math.Irreducible

/-!
# Replacing a loop in an open set by straight segments

Subdivide using open balls inside the set. A subpath and its chord are
homotopic in the same ball. If all the chords can be joined to one point
by straight segments inside the set, their concatenation is contractible.
-/

namespace Theory.PolygonalLoops

open Set
open scoped unitInterval
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S T : Set V}

omit [NormedSpace ℝ V] in
theorem inside (hs : T ⊆ S) (h : IsSimplyConnected T) {x y : S} (p q : Path x y)
    (hp : ∀ t, (p t).val ∈ T) (hq : ∀ t, (q t).val ∈ T) : p.Homotopic q := by
  have hx : x.val ∈ T := by simpa using hp 0
  have hy : y.val ∈ T := by simpa using hp 1
  let lift (u : Path x y) (hu : ∀ t, (u t).val ∈ T) : Path (⟨x.val, hx⟩ : T) ⟨y.val, hy⟩ :=
    { toFun := fun t => ⟨(u t).val, hu t⟩
      continuous_toFun := (continuous_subtypeVal.comp u.continuous).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let _ : SimplyConnectedSpace T := h
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    (ContinuousMap.inclusion hs)

private theorem chord {x y : S} (p : Path x y) (hT : Convex ℝ T) (hs : T ⊆ S)
    (hp : ∀ t, (p t).val ∈ T) :
    ∃ q : Path x y, p.Homotopic q ∧ ∀ t, (q t).val ∈ segment ℝ x.val y.val := by
  have hx : x.val ∈ T := by simpa using hp 0
  have hy : y.val ∈ T := by simpa using hp 1
  let u := Path.segment x.val y.val
  have hu (t) : u t ∈ segment ℝ x.val y.val := by
    rw [← Path.range_segment]
    exact ⟨t, rfl⟩
  have ht t := hT.segment_subset hx hy (hu t)
  let q : Path x y :=
    { toFun := fun t => ⟨u t, hs (ht t)⟩
      continuous_toFun := u.continuous.subtype_mk _
      source' := Subtype.ext u.source
      target' := Subtype.ext u.target }
  let _ := hT.contractibleSpace ⟨x.val, hx⟩
  exact ⟨q, inside hs (by unfold IsSimplyConnected; infer_instance) p q hp ht, hu⟩

/-- Partition a path so that every piece and its chord lie in one ball. -/
private theorem subdivision (hs : IsOpen S) {x : S} (p : Path x x) :
    ∃ (t : ℕ → I) (N : ℕ), t 0 = 0 ∧ t N = 1 ∧
    ∀ i : ℕ, ∃ q : Path (p (t i)) (p (t (i + 1))),
      (p.subpath (t i) (t (i + 1))).Homotopic q ∧
      ∀ r, (q r).val ∈ segment ℝ (p (t i)).val (p (t (i + 1))).val := by
  choose ε hε he using fun r : I => Metric.isOpen_iff.mp hs (p r).val (p r).property
  let c := fun r : I => (fun s => (p s).val) ⁻¹' Metric.ball (p r).val (ε r)
  have ho (r) : IsOpen (c r) :=
    Metric.isOpen_ball.preimage (continuous_subtypeVal.comp p.continuous)
  have hc : univ ⊆ ⋃ r, c r :=
    fun r _ => mem_iUnion_of_mem r (Metric.mem_ball_self (hε r))
  obtain ⟨t, ht, hm, ⟨N, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval ho hc
  refine ⟨t, N, ht, hn N le_rfl, fun i => ?_⟩
  obtain ⟨r, hr⟩ := hsub i
  apply chord _ (convex_ball _ _) (he r)
  intro s
  have h : p.subpath (t i) (t (i + 1)) s ∈ range (p.subpath (t i) (t (i + 1))) := ⟨s, rfl⟩
  rw [Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ i))] at h
  obtain ⟨b, hb, e⟩ := h
  rw [← e]
  exact hr hb

/-- A criterion for simple connectivity of open sets. Only those points
of each segment that are in S need to be visible from the chosen point. -/
theorem simply_connected (hs : IsOpen S) (hc : IsPathConnected S)
    (cone : ∀ N : ℕ, ∀ v : Fin N → V, ∃ z ∈ S, ∀ i j, ∀ y ∈ segment ℝ (v i) (v j),
      y ∈ S → segment ℝ z y ⊆ S) : SimplyConnectedSpace S := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨isPathConnected_iff_pathConnectedSpace.mp hc, ?_⟩
  intro x p
  obtain ⟨t, N, h0, hn, chords⟩ := subdivision hs p
  obtain ⟨z, hz, hv⟩ := cone (N + 1) (fun i => (p (t i.val)).val)
  let T := {y : V | segment ℝ z y ⊆ S}
  have hts : T ⊆ S := fun y hy => hy (right_mem_segment ℝ z y)
  have ht : StarConvex ℝ z T := by
    apply starConvex_iff_segment_subset.mpr
    intro y hy w hw
    exact ((convex_segment z y).segment_subset (left_mem_segment _ _ _) hw).trans hy
  have hz' : z ∈ T := by simp [T, hz]
  have hsc : IsSimplyConnected T := by
    let _ := ht.contractibleSpace ⟨z, hz'⟩
    unfold IsSimplyConnected
    infer_instance
  have chain (m : ℕ) (hm : m ≤ N) :
      ∃ q : Path (p (t 0)) (p (t m)), (p.subpath (t 0) (t m)).Homotopic q ∧
        ∀ r, (q r).val ∈ T := by
    induction m with
    | zero =>
      rw [Path.subpath_self]
      refine ⟨_, Path.Homotopic.refl _, fun _ => ?_⟩
      exact hv ⟨0, by omega⟩ ⟨0, by omega⟩ _ (left_mem_segment ℝ _ _) (p (t 0)).property
    | succ m ih =>
      obtain ⟨q, hq, hqt⟩ := ih (by omega)
      obtain ⟨r, hr, hrt⟩ := chords m
      have e : (p.subpath (t 0) (t (m + 1))).Homotopic
          ((p.subpath (t 0) (t m)).trans (p.subpath (t m) (t (m + 1)))) :=
        ⟨(Path.Homotopy.subpathTransSubpath _ _ _ _).symm⟩
      refine ⟨q.trans r, e.trans (hq.hcomp hr), fun s => ?_⟩
      rw [Path.trans_apply]
      split
      · exact hqt _
      · exact hv ⟨m, by omega⟩ ⟨m + 1, by omega⟩ _ (hrt _) (r _).property
  have done := chain N le_rfl
  rw [h0, hn, Path.subpath_zero_one] at done
  obtain ⟨q, hq, hqt⟩ := done
  let q' : Path x x := q.cast p.source.symm p.target.symm
  have he : p.Homotopic q' := hq.pathCast p.source.symm p.target.symm
  have hx : x.val ∈ T := by
    have h : (q' 0).val ∈ T := hqt 0
    simpa using h
  exact he.trans (inside hts hsc q' (Path.refl x) hqt (fun _ => hx))

end
end Theory.PolygonalLoops
