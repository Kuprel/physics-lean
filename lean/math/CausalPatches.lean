import Mathlib
import math.Irreducible

/-!
# Extending compactness from a causal patch to its interior

Write J x y for causal reachability. In a compact coordinate neighborhood
the relation for curves staying inside has compact graph. A path ending
in the interior either stays in this neighborhood or has a last entry
through the frontier. These are local properties only. In particular
curves with both endpoints inside may leave and return.
-/
namespace Theory.CausalPatches
open Set Filter Topology
noncomputable section
variable {M : Type*} [MetricSpace M] {J : M → M → Prop} {F : Set M}

structure Patch (J : M → M → Prop) where
  K : Set M
  link : Set (M × M)
  compact : IsCompact K
  edges : IsCompact link
  causal : ∀ {x y}, (x,y) ∈ link → J x y
  entry : ∀ {x y}, J x y → y ∈ interior K →
    (x,y) ∈ link ∨ ∃ z ∈ frontier K, J x z ∧ (z,y) ∈ link

/-- Pairs with first endpoint in F and last endpoint in s. -/
def pairs (J : M → M → Prop) (F s : Set M) : Set (M × M) :=
  {e | e.1 ∈ F ∧ e.2 ∈ s ∧ J e.1 e.2}

def good (J : M → M → Prop) (F : Set M) : Set M :=
  {x | ∃ u ∈ 𝓝 x, IsCompact (pairs J F (closure u))}

theorem open_good : IsOpen (good J F) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨u,hu,hc⟩
  exact mem_of_superset (interior_mem_nhds.mpr hu)
    (fun y hy => ⟨u,mem_interior_iff_mem_nhds.mp hy,hc⟩)

theorem restrict_pairs {s t : Set M} (hc : IsCompact (pairs J F t))
    (hs : IsClosed s) (sub : s ⊆ t) : IsCompact (pairs J F s) := by
  have e : pairs J F s = pairs J F t ∩ Prod.snd ⁻¹' s := by
    ext p
    exact ⟨fun h => ⟨⟨h.1,sub h.2.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2.2⟩⟩
  rw [e]
  exact hc.inter_right (hs.preimage continuous_snd)

theorem compact_pairs {s : Set M} (hc : IsCompact s) (hs : s ⊆ good J F) :
    IsCompact (pairs J F s) := by
  suffices IsCompact (pairs J F (closure s)) by rwa [hc.isClosed.closure_eq] at this
  refine hc.induction_on (p:=fun t => IsCompact (pairs J F (closure t))) ?_ ?_ ?_ ?_
  · simp [pairs]
  · exact fun _ _ h ht => restrict_pairs ht isClosed_closure (closure_mono h)
  · intro u v hu hv
    have e : pairs J F (closure (u ∪ v)) = pairs J F (closure u) ∪ pairs J F (closure v) := by
      ext p
      simp only [pairs,closure_union,mem_ofPred_eq,mem_union]
      tauto
    rw [e]
    exact hu.union hv
  · intro x hx
    obtain ⟨u,hu,he⟩ := hs hx
    exact ⟨u,mem_nhdsWithin_of_mem_nhds hu,he⟩

def compose (P Q : Set (M × M)) := {e : M × M | ∃ y, (e.1,y) ∈ P ∧ (y,e.2) ∈ Q}

theorem compact_compose {P Q : Set (M × M)} (hp : IsCompact P) (hq : IsCompact Q) :
    IsCompact (compose P Q) := by
  let A := (P ×ˢ Q) ∩ {z : (M × M) × (M × M) | z.1.2 = z.2.1}
  have ha : IsCompact A := (hp.prod hq).inter_right (isClosed_eq
    continuous_fst.snd continuous_snd.fst)
  have e : compose P Q = (fun z : (M × M) × (M × M) => (z.1.1,z.2.2)) '' A := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨z,hxz,hzy⟩
      exact ⟨((x,z),(z,y)),⟨⟨hxz,hzy⟩,rfl⟩,rfl⟩
    · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨hab,hcd⟩,he⟩,h⟩
      change b = c at he
      change (a,d) = (x,y) at h
      cases h
      subst c
      exact ⟨_,hab,hcd⟩
  rw [e]
  exact ha.image (continuous_fst.fst.prodMk continuous_snd.snd)

namespace Patch
variable (P : Patch J)

def entries (s : Set M) := P.link ∩ (frontier P.K ×ˢ s)
theorem compact_entries {s : Set M} (hs : IsClosed s) : IsCompact (P.entries s) :=
  P.edges.inter_right (isClosed_frontier.prod hs)

theorem inherit_compact (hj : ∀ {x y z}, J x y → J y z → J x z)
    (hf : IsClosed F) {s : Set M} (hs : IsClosed s) (sub : s ⊆ interior P.K)
    (hg : Prod.fst '' P.entries s ⊆ good J F) : IsCompact (pairs J F s) := by
  have h := P.compact_entries hs
  have e : pairs J F s = (P.link ∩ (F ×ˢ s)) ∪
      compose (pairs J F (Prod.fst '' P.entries s)) (P.entries s) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hx,hy,hxy⟩
      rcases P.entry hxy (sub hy) with h|⟨z,hz,hxz,hzy⟩
      · exact Or.inl ⟨h,hx,hy⟩
      have ez : (z,y) ∈ P.entries s := ⟨hzy,hz,hy⟩
      exact Or.inr ⟨z,⟨hx,⟨(z,y),ez,rfl⟩,hxz⟩,ez⟩
    · rintro (⟨h,hx,hy⟩|⟨z,⟨hx,_,hxz⟩,hzy,_,hy⟩)
      · exact ⟨hx,hy,P.causal h⟩
      exact ⟨hx,hy,hj hxz (P.causal hzy)⟩
  rw [e]
  exact (P.edges.inter_right (hf.prod hs)).union
    (compact_compose (compact_pairs (h.image continuous_fst) hg) h)

theorem escape (hj : ∀ {x y z}, J x y → J y z → J x z)
    (hf : IsClosed F) {x : M} (hx : x ∈ interior P.K) (bad : x ∉ good J F) :
    ∃ y ∈ frontier P.K, y ∉ good J F ∧ J y x := by
  by_contra! h
  let C := P.link ∩ ((frontier P.K ∩ (good J F)ᶜ) ×ˢ (univ : Set M))
  have hc : IsCompact C := P.edges.inter_right
    ((isClosed_frontier.inter open_good.isClosed_compl).prod isClosed_univ)
  have he : x ∉ Prod.snd '' C := by
    rintro ⟨⟨y,z⟩,⟨hyz,⟨hy,hn⟩,_⟩,rfl⟩
    exact h y hy hn (P.causal hyz)
  have hu := inter_mem (isOpen_interior.mem_nhds hx)
    ((hc.image continuous_snd).isClosed.isOpen_compl.mem_nhds he)
  obtain ⟨u,hux,cl,sub⟩ := exists_mem_nhds_isClosed_subset hu
  apply bad
  refine ⟨u,hux,?_⟩
  rw [cl.closure_eq]
  apply P.inherit_compact hj hf cl (sub.trans inter_subset_left)
  rintro _ ⟨⟨y,z⟩,⟨hyz,hy,hz⟩,rfl⟩
  by_contra hn
  exact (sub hz).2 ⟨(y,z),⟨hyz,⟨hy,hn⟩,mem_univ _⟩,rfl⟩
end Patch
end
end Theory.CausalPatches
