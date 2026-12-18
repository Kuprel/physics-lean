import math.CauchySlab

/-!
# Open domains of dependence and small causal shadows
-/
namespace Theory.CauchyEvolution
noncomputable section
open CausalPatches Set Filter Topology

variable {M : Type} [MetricSpace M]

namespace Slicing
variable (S : Slicing M) {p q : M} {a s : ℝ} {U : Set M}

def domain (a : ℝ) (U : Set M) := {p | S.shadow a p ⊆ U}

theorem domain_sub (a U) : S.domain a U ⊆ U := fun p h => h (S.self a p)

theorem domain_down (h : p ∈ S.domain a U) : S.shadow a p ⊆ S.domain a U :=
  fun _ hx => (S.nested hx).trans h

theorem open_domain (a) (hu : IsOpen U) : IsOpen (S.domain a U) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨B,hb⟩ := (S.level a).local_cover p
  let Z := {z : M × M | z.1 ∈ S.shadow a z.2 ∧ z.2 ∈ B.K} ∩ (Prod.fst ⁻¹' Uᶜ)
  have c : IsCompact Z :=
    (S.compact_graph a B.compact).inter_right (hu.isClosed_compl.preimage continuous_fst)
  have hn : p ∉ Prod.snd '' Z := by
    rintro ⟨⟨x,y⟩,⟨⟨hx,_⟩,hn⟩,rfl⟩
    exact hn (hp hx)
  refine mem_of_superset (inter_mem (mem_interior_iff_mem_nhds.mp hb)
    ((c.image continuous_snd).isClosed.isOpen_compl.mem_nhds hn)) ?_
  intro q hq r hr
  by_contra he
  exact hq.2 ⟨(r,q),⟨⟨hr,hq.1⟩,he⟩,rfl⟩

theorem close_time (h : q ∈ S.shadow s p) :
    |S.t q - S.t p| ≤ |s-S.t p| := by
  rcases mem_uIcc.mp (S.between h) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h.2),
      abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
    linarith [h.1]
  rw [abs_of_nonneg (sub_nonneg.mpr h.1),
    abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
  linarith [h.2]

theorem narrow (hu : U ∈ 𝓝 p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, |s-S.t p| < δ → S.shadow s p ⊆ U := by
  let K := S.shadow (S.t p-1) p ∪ S.shadow (S.t p+1) p
  have hi : ∀ s, |s-S.t p| < 1 → S.shadow s p ⊆ K := by
    intro s hs
    rcases le_total s (S.t p) with l|l
    · exact (S.shorter (mem_uIcc.mpr (Or.inl
        ⟨by linarith [(abs_lt.mp hs).1],l⟩))).trans subset_union_left
    exact (S.shorter (mem_uIcc.mpr (Or.inr
      ⟨l,by linarith [(abs_lt.mp hs).2]⟩))).trans subset_union_right
  have hk : IsCompact K := (S.compact _ _).union (S.compact _ _)
  by_cases h : (K ∩ (interior U)ᶜ).Nonempty
  · obtain ⟨q,hq,hmin⟩ := (hk.inter_right isOpen_interior.isClosed_compl).exists_isMinOn
      h (show Continuous (fun x => |S.t x - S.t p|) from
        (S.time.sub continuous_const).abs).continuousOn
    have l : 0 < |S.t q - S.t p| := by
      refine abs_pos.mpr (sub_ne_zero.mpr fun e => hq.2 ?_)
      have eq : q = p := hq.1.elim (fun t => S.diagonal t e) (fun t => S.diagonal t e)
      rw [eq]
      exact mem_interior_iff_mem_nhds.mpr hu
    refine ⟨min 1 |S.t q-S.t p|,lt_min zero_lt_one l,fun s hs x hx => ?_⟩
    by_contra hn
    exact (hmin (show x ∈ K ∩ (interior U)ᶜ from
      ⟨hi s (lt_min_iff.mp hs).1 hx,fun hh => hn (interior_subset hh)⟩)).not_gt
      ((S.close_time hx).trans_lt (lt_min_iff.mp hs).2)
  exact ⟨1,zero_lt_one,fun s hs x hx => by_contra fun hn =>
    h ⟨x,hi s hs hx,fun hh => hn (interior_subset hh)⟩⟩

end Slicing

end
end Theory.CauchyEvolution
