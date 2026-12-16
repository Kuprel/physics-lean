import FromAxioms.CausalChains

/-!
# Compact causal diamonds from an acausal Cauchy hypersurface

Above and below are the closed sides of a hypersurface, including
the surface itself. The crossing conditions are its two domains of
dependence. No global time function, causal simplicity or compactness
of the space of curves is used.
-/
namespace FromAxioms.CausalPatches
open Set Topology Filter
noncomputable section
variable {M : Type*} [MetricSpace M] {J : M → M → Prop}

structure Section (J : M → M → Prop) where
  trans : ∀ {x y z}, J x y → J y z → J x z
  paths : Paths J
  local_cover : ∀ x, ∃ P : LocalLink J, x ∈ interior P.K
  F : Set M
  G : Set M
  above : IsClosed F
  below : IsClosed G
  cover : ∀ x, x ∈ F ∨ x ∈ G
  up : ∀ {x y}, x ∈ F → J x y → y ∈ F
  down : ∀ {x y}, y ∈ G → J x y → x ∈ G
  acausal : ∀ {x y}, x ∈ F ∩ G → y ∈ F ∩ G → J x y → x = y
  past : Crossing J F G
  future : Crossing (rev J) G F

namespace Section
variable (S : Section J)

def reverse : Section (rev J) where
  trans h k := S.trans k h
  paths := S.paths.reverse
  local_cover x := by
    obtain ⟨P,h⟩ := S.local_cover x
    exact ⟨P.reverse,h⟩
  F := S.G
  G := S.F
  above := S.below
  below := S.above
  cover x := (S.cover x).symm
  up h k := S.down h k
  down h k := S.up h k
  acausal h k j := (S.acausal ⟨k.2,k.1⟩ ⟨h.2,h.1⟩ j).symm
  past := S.future
  future := S.past

theorem truncated {L : Set M} (hc : IsCompact L) : IsCompact (pairs J S.F L) := by
  refine compact_past (J:=J) ?_ S.trans S.above S.up
    (S.past.ends S.paths S.trans S.up S.down S.acausal) hc
  intro x
  obtain ⟨P,hp⟩ := S.local_cover x
  exact ⟨P.patch S.paths,hp⟩

theorem through {p q : M} (hp : p ∈ S.G) (hq : q ∈ S.F) (h : J p q) :
    ∃ z ∈ S.F ∩ S.G, J p z ∧ J z q := by
  obtain ⟨c,hc,h0,h1⟩ := S.paths p q h
  subst p q
  have conn := isPreconnected_Icc.image c hc.1
  obtain ⟨z,⟨t,ht,he⟩,hf,hg⟩ := isPreconnected_closed_iff.mp conn S.F S.G S.above S.below
    (fun x _ => S.cover x) ⟨_,⟨1,right_mem_Icc.mpr zero_le_one,rfl⟩,hq⟩
    ⟨_,⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩,hp⟩
  subst z
  exact ⟨c t,⟨hf,hg⟩,hc.2 0 t le_rfl ht.1 ht.2,hc.2 t 1 ht.1 ht.2 le_rfl⟩

include S in
theorem compact_relation {L : Set M} (hl : IsCompact L) :
    IsCompact {z : M × M | z.1 ∈ L ∧ z.2 ∈ L ∧ J z.1 z.2} := by
  let A := pairs J S.F L
  let B := Prod.swap '' pairs (rev J) S.G L
  have a : IsCompact A := S.truncated hl
  have b : IsCompact B := (S.reverse.truncated hl).image continuous_swap
  have e (x y : M) : (x,y) ∈ B ↔ y ∈ S.G ∧ x ∈ L ∧ J x y := by
    constructor
    · rintro ⟨⟨u,v⟩,h,he⟩
      change (v,u) = (x,y) at he
      cases he
      exact h
    exact fun h => ⟨(y,x),h,rfl⟩
  have eq : {z : M × M | z.1 ∈ L ∧ z.2 ∈ L ∧ J z.1 z.2} =
      (A ∪ B ∪ compose B A) ∩ (L ×ˢ L) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hx,hy,hj⟩
      refine ⟨?_,hx,hy⟩
      rcases S.cover x with f|g
      · exact Or.inl (Or.inl ⟨f,hy,hj⟩)
      rcases S.cover y with f|g'
      · obtain ⟨z,⟨fz,gz⟩,u,v⟩ := S.through g f hj
        exact Or.inr ⟨z,(e x z).mpr ⟨gz,hx,u⟩,fz,hy,v⟩
      exact Or.inl (Or.inr ((e x y).mpr ⟨g',hx,hj⟩))
    · rintro ⟨h,hx,hy⟩
      refine ⟨hx,hy,?_⟩
      rcases h with (h|h)|⟨z,h,k⟩
      · exact h.2.2
      · exact ((e x y).mp h).2.2
      exact S.trans ((e x z).mp h).2.2 k.2.2
  rw [eq]
  exact ((a.union b).union (compact_compose b a)).inter_right (hl.isClosed.prod hl.isClosed)

include S in
theorem closed : IsClosed {z : M × M | J z.1 z.2} := by
  apply isClosed_of_closure_subset
  rintro ⟨x,y⟩ h
  obtain ⟨P,hp⟩ := S.local_cover x
  obtain ⟨Q,hq⟩ := S.local_cover y
  have cl := (S.compact_relation (P.compact.union Q.compact)).isClosed
  by_contra bad
  have mem : (x,y) ∈ interior P.K ×ˢ interior Q.K ∩
      {z : M × M | z.1 ∈ P.K ∪ Q.K ∧ z.2 ∈ P.K ∪ Q.K ∧ J z.1 z.2}ᶜ :=
    ⟨⟨hp,hq⟩,fun h => bad h.2.2⟩
  obtain ⟨⟨u,v⟩,⟨⟨hu,hv⟩,outside⟩,j⟩ := mem_closure_iff.mp h _
    ((isOpen_interior.prod isOpen_interior).inter cl.isOpen_compl) mem
  exact outside ⟨Or.inl (interior_subset hu),Or.inr (interior_subset hv),j⟩

include S in
theorem diamond (p q : M) : IsCompact {x | J p x ∧ J x q} := by
  have a := (S.truncated (isCompact_singleton (x:=q))).image continuous_fst
  have b := (S.reverse.truncated (isCompact_singleton (x:=p))).image continuous_fst
  refine (a.union b).of_isClosed_subset ?_ ?_
  · exact (S.closed.preimage (continuous_const.prodMk continuous_id)).inter
      (S.closed.preimage (continuous_id.prodMk continuous_const))
  intro x hx
  rcases S.cover x with f|g
  · exact Or.inl ⟨(x,q),⟨f,rfl,hx.2⟩,rfl⟩
  exact Or.inr ⟨(x,p),⟨g,rfl,hx.1⟩,rfl⟩
end Section
end
end FromAxioms.CausalPatches
