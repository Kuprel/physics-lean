import math.WilsonWalk

/-!
# A finite collection of rotations without a common fixed direction

A positive continuous penalty works for every vector and remains
positive in a neighborhood of a single tuple of rotations.
-/

set_option autoImplicit false

namespace Theory.WilsonWalk
noncomputable section
open Set Filter Topology Metric
open scoped Classical

variable {G E : Type} [TopologicalSpace G] [CompactSpace G] [T2Space G] [Nonempty G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (A : G → E →ₗᵢ[ℝ] E) (c : Continuous (fun p : G × E => A p.1 p.2))
  (h : ∀ v : E, (∀ g : G, A g v = v) → v = 0)


omit [FiniteDimensional ℝ E] in
theorem strict_turn {v w : E} (a : ‖v‖ = 1) (b : ‖w‖ = 1) (e : w ≠ v) :
    ‖v+w‖ < 2 := by
  have z := parallelogram_law_with_norm ℝ v w
  rw [a,b] at z
  nlinarith only [z,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm e)))]

include h in
omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
theorem finite_turns :
    ∃ m : ℕ, 0 < m ∧ ∃ H : Fin m → G,
      ∀ v : E, ‖v‖ = 1 → ∃ i, ‖v+A (H i) v‖ < 2 := by
  let U (g : G) := {v : E | ‖v+A g v‖ < 2}
  have o (g : G) : IsOpen (U g) :=
    isOpen_lt (continuous_id.add (A g).continuous).norm continuous_const
  have j : sphere (0 : E) 1 ⊆ ⋃ g : G, U g := by
    intro v t
    rw [mem_sphere_zero_iff_norm] at t
    obtain ⟨g,r⟩ : ∃ g, A g v ≠ v := by
      by_contra! d
      simp [h v d] at t
    exact mem_iUnion.mpr ⟨g,strict_turn t (((A g).norm_map v).trans t) r⟩
  obtain ⟨s,hs⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover U o j
  obtain ⟨g⟩ := ‹Nonempty G›
  let t := insert g s
  let e := Fintype.equivFin t
  have ht : Nonempty t := ⟨⟨g, Finset.mem_insert_self g s⟩⟩
  refine ⟨Fintype.card t,Fintype.card_pos,fun i => (e.symm i).val,?_⟩
  intro v d
  obtain ⟨u,hu⟩ := mem_iUnion.mp (hs (mem_sphere_zero_iff_norm.mpr d))
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  exact ⟨e ⟨u,Finset.mem_insert_of_mem i⟩,by simp only [e.symm_apply_apply]; exact hi⟩


include c in
omit [CompactSpace G] [T2Space G] [Nonempty G] in
theorem turns_near {m : ℕ} {H : Fin m → G}
    (t : ∀ v : E, ‖v‖ = 1 → ∃ i, ‖v+A (H i) v‖ < 2) :
    ∃ U : Set (Fin m → G), IsOpen U ∧ H ∈ U ∧ ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      ∀ P ∈ U, ∀ v : E, ‖v‖ = 1 → ∃ i, ‖v+A (P i) v‖ < 2-2*κ := by
  let W (i : Fin m) := {p : ((Fin m → G) × ℝ) × E | ‖p.2+A (p.1.1 i) p.2‖ < 2-2*p.1.2}
  have o (i : Fin m) : IsOpen (W i) := by
    have q := c.comp (((continuous_apply i).comp
      ((continuous_fst (X := (Fin m → G)) (Y := ℝ)).comp
        (continuous_fst (Y := E)))).prodMk continuous_snd)
    exact isOpen_lt (continuous_snd.add q).norm
      (continuous_const.sub (continuous_const.mul (continuous_snd.comp continuous_fst)))
  obtain ⟨V,W',a,_,b,d,e⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (H,(0:ℝ)))) (isCompact_sphere (0:E) 1) (isOpen_iUnion o)
    (by
      rintro ⟨⟨P,r⟩,v⟩ ⟨l,z⟩
      have w : (P,r) = (H,0) := l
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
      obtain ⟨i,j⟩ := t v (mem_sphere_zero_iff_norm.mp z)
      exact mem_iUnion.mpr ⟨i,by simpa [W] using j⟩)
  obtain ⟨U,u,L,l,k⟩ := mem_nhds_prod_iff.mp (a.mem_nhds (b (mem_singleton (H,0))))
  obtain ⟨κ,hκ,κL,hκ'⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ∈ L ∧ κ < 1 :=
    ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi (0:ℝ))).and
      (mem_nhdsWithin_of_mem_nhds (inter_mem l (gt_mem_nhds zero_lt_one)))).exists
  refine ⟨interior U,isOpen_interior,mem_interior_iff_mem_nhds.mpr u,
    κ,hκ,hκ'.le,?_⟩
  intro P P' v z
  obtain ⟨i,hi⟩ := mem_iUnion.mp (e (show ((P,κ),v) ∈ V ×ˢ W' from
    ⟨k ⟨interior_subset P',κL⟩,d (mem_sphere_zero_iff_norm.mpr z)⟩))
  exact ⟨i,hi⟩



include c h in
theorem turning_penalty :
    ∃ m : ℕ, 0 < m ∧ ∃ H : Fin m → G, ∃ δ : C(Fin m → G,ℝ),
      0 < δ H ∧ (∀ P, δ P ∈ Icc 0 1) ∧
        ∀ P (v : E), ∃ i, ‖v+A (P i) v‖ ≤ (2-2*δ P)*‖v‖ := by
  obtain ⟨m,p,H,t⟩ := finite_turns A h
  obtain ⟨U,o,b,κ,r,l,j⟩ := turns_near A c t
  obtain ⟨f,q,y,k⟩ := exists_continuous_zero_one_of_isClosed o.isClosed_compl
    (isClosed_singleton (x := H)) (disjoint_singleton_right.mpr (not_not.mpr b))
  have d : f H = 1 := y (mem_singleton H)
  have a (P : Fin m → G) : (κ • f) P = κ * f P := rfl
  refine ⟨m,p,H,κ • f,by rwa [a,d,mul_one],?_,?_⟩
  · intro P
    rw [a]
    exact ⟨mul_nonneg r.le (k P).1,(mul_le_of_le_one_right r.le (k P).2).trans l⟩
  intro P v
  rw [a]
  by_cases e : v = 0
  · exact ⟨⟨0,p⟩,by simp [e]⟩
  by_cases w : P ∈ U
  · have n := norm_pos_iff.mpr e
    obtain ⟨i,z⟩ := j P w (‖v‖⁻¹ • v)
      (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr n),inv_mul_cancel₀ n.ne'])
    rw [map_smul,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr n),
      inv_mul_lt_iff₀ n,mul_comm ‖v‖] at z
    exact ⟨i,z.le.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (by gcongr; exact mul_le_of_le_one_right r.le (k P).2) _) n.le)⟩
  · have u : f P = 0 := q w
    refine ⟨⟨0,p⟩,(norm_add_le _ _).trans ?_⟩
    rw [u,mul_zero,mul_zero,sub_zero,LinearIsometry.norm_map,two_mul]


end
end Theory.WilsonWalk
