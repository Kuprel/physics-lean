import FromAxioms.CauchyDiamonds

/-!
# Compact fronts force compact Cauchy sections

For a source S and its front E, consider the points that can send a
timelike curve to the chronological future of S. This is an open set.
A path starting outside the causal future must cross E to enter the
chronological future. Hence this open set equals J⁺(S) ∪ J⁻(E). When
S and E are compact the union is closed, so it fills a connected
spacetime. The two truncated compactness results now bound the entire
Cauchy section. The argument uses no projection or time function.
-/
namespace FromAxioms.CausalPatches
open Set
noncomputable section
variable {M : Type*} [MetricSpace M] {J I : M → M → Prop}

def reach (J : M → M → Prop) (s : Set M) : Set M := {y | ∃ x ∈ s, J x y}
def front (J I : M → M → Prop) (s : Set M) := reach J s \ reach I s

theorem reach_closed (hc : IsClosed {e : M × M | J e.1 e.2}) {s : Set M}
    (hs : IsCompact s) : IsClosed (reach J s) := by
  let _ := isCompact_iff_compactSpace.mp hs
  let p : s × M → M × M := fun e => (e.1.val,e.2)
  have e : reach J s = Prod.snd '' (p ⁻¹' {e | J e.1 e.2}) := by
    ext y
    exact ⟨fun ⟨x,hx,h⟩ => ⟨(⟨x,hx⟩,y),h,rfl⟩,by
      rintro ⟨⟨x,z⟩,h,rfl⟩
      exact ⟨x.val,x.property,h⟩⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ (hc.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

theorem reach_open (h : ∀ x, IsOpen {y | I x y}) (s : Set M) : IsOpen (reach I s) := by
  rw [show reach I s = ⋃ x ∈ s, {y | I x y} by ext; simp [reach]]
  exact isOpen_biUnion fun x _ => h x

structure Chronology (J I : M → M → Prop) : Prop where
  future : ∀ x, IsOpen {y | I x y}
  past : ∀ y, IsOpen {x | I x y}
  causal : ∀ ⦃x y⦄, I x y → J x y
  push : ∀ ⦃x y z⦄, J x y → I y z → I x z
  later : ∀ x, ∃ y, I x y

namespace Section
variable (S : Section J) (C : Chronology J I) {s : Set M}
include S C

theorem closed_front (hs : IsCompact s) : IsClosed (front J I s) :=
  (reach_closed S.closed hs).sdiff (reach_open C.future s)

theorem cross_front (hs : IsCompact s) {x y : M} (hx : x ∉ reach J s)
    (hy : y ∈ reach I s) (h : J x y) : x ∈ reach (rev J) (front J I s) := by
  obtain ⟨c,hc,h0,h1⟩ := S.paths x y h
  subst x y
  have hp := isPreconnected_Icc.image c hc.1
  obtain ⟨p,⟨t,ht,rfl⟩,a,b⟩ := isPreconnected_closed_iff.mp hp (reach J s) (reach I s)ᶜ
    (reach_closed S.closed hs) (reach_open C.future s).isClosed_compl
    (by
      intro z _
      by_cases hz : z ∈ reach I s
      · obtain ⟨q,hq,e⟩ := hz
        exact Or.inl ⟨q,hq,C.causal e⟩
      exact Or.inr hz)
    (by
      obtain ⟨q,hq,e⟩ := hy
      exact ⟨_,⟨1,right_mem_Icc.mpr zero_le_one,rfl⟩,q,hq,C.causal e⟩)
    ⟨_,⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩,by
      rintro ⟨q,hq,e⟩
      exact hx ⟨q,hq,C.causal e⟩⟩
  exact ⟨c t,⟨a,b⟩,hc.2 _ _ le_rfl ht.1 ht.2⟩

theorem identity (hs : IsCompact s) :
    reach (rev I) (reach I s) = reach J s ∪ reach (rev J) (front J I s) := by
  ext x
  constructor
  · rintro ⟨y,hy,h⟩
    by_cases hx : x ∈ reach J s
    · exact Or.inl hx
    exact Or.inr (S.cross_front C hs hx hy (C.causal h))
  rintro (⟨p,hp,hpx⟩|⟨q,⟨⟨p,hp,hpq⟩,_⟩,hxq⟩)
  · obtain ⟨y,h⟩ := C.later x
    exact ⟨y,⟨p,hp,C.push hpx h⟩,h⟩
  obtain ⟨y,h⟩ := C.later q
  exact ⟨y,⟨p,hp,C.push hpq h⟩,C.push hxq h⟩

theorem compact_of_front [PreconnectedSpace M] (hs : IsCompact s) (ne : s.Nonempty)
    (he : IsCompact (front J I s)) : IsCompact (S.F ∩ S.G) := by
  have op := reach_open (I:=rev I) C.past (reach I s)
  rw [S.identity C hs] at op
  have cl := (reach_closed S.closed hs).union (reach_closed S.reverse.closed he)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hxy⟩ := C.later x
  have all := IsClopen.eq_univ ⟨cl,op⟩ ⟨y,Or.inl ⟨x,hx,C.causal hxy⟩⟩
  have a := (S.reverse.truncated hs).image continuous_fst
  have b := (S.truncated he).image continuous_fst
  refine (a.union b).of_isClosed_subset (S.above.inter S.below) ?_
  intro p hp
  have h : p ∈ reach J s ∪ reach (rev J) (front J I s) := all.symm ▸ mem_univ p
  rcases h with ⟨q,hq,e⟩|⟨q,hq,e⟩
  · exact Or.inl ⟨(p,q),⟨hp.2,hq,e⟩,rfl⟩
  exact Or.inr ⟨(p,q),⟨hp.1,hq,e⟩,rfl⟩
end Section
end
end FromAxioms.CausalPatches
