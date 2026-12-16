import FromAxioms.TrappedFront

/-!
# The future horismos in a Cauchy splitting

Work in coordinates (x,t) given by a Cauchy temporal function and
timelike flow. A compact source need not be globally achronal.
Closed causal relation, open chronology and the timelike push-up rule
give a closed nonempty achronal front with open projection.
-/
namespace FromAxioms.CauchyFront
open Set Filter Topology
variable {X P : Type*} [TopologicalSpace X]
abbrev Event (X : Type*) := X × ℝ

structure Causality (X : Type*) [TopologicalSpace X] where
  J : Event X → Event X → Prop
  I : Event X → Event X → Prop
  closed : IsClosed {z : Event X × Event X | J z.1 z.2}
  openFuture : ∀ p, IsOpen {q | I p q}
  refl : ∀ p, J p p
  causal : ∀ {p q}, I p q → J p q
  time : ∀ {p q}, I p q → p.2 < q.2
  vertical : ∀ x : X, ∀ {s t : ℝ}, s < t → I (x,s) (x,t)
  push : ∀ {p q r}, J p q → I q r → I p r

namespace Causality
variable (C : Causality X) (S : P → Event X)
def cone := {q | ∃ p, C.J (S p) q}
def future := {q | ∃ p, C.I (S p) q}
def front := C.cone S \ C.future S

theorem open_future : IsOpen (C.future S) := by
  rw [future, show {q | ∃ p, C.I (S p) q} = ⋃ p, {q | C.I (S p) q} by ext; simp]
  exact isOpen_iUnion fun p => C.openFuture _

theorem pushup {q r : Event X} (hq : q ∈ C.cone S) (h : C.I q r) : r ∈ C.future S := by
  obtain ⟨p,hp⟩ := hq
  exact ⟨p,C.push hp h⟩

theorem achronal {q r : Event X} (hq : q ∈ C.front S) (hr : r ∈ C.front S) :
    ¬C.I q r := fun h => hr.2 (C.pushup S hq.1 h)

variable [TopologicalSpace P] [CompactSpace P]

theorem closed_cone (hs : Continuous S) : IsClosed (C.cone S) := by
  let A := {z : P × Event X | C.J (S z.1) z.2}
  have hc : IsClosed A := C.closed.preimage
    ((hs.comp continuous_fst).prodMk continuous_snd)
  have e : C.cone S = Prod.snd '' A := by
    ext q
    exact ⟨fun ⟨p,hp⟩ => ⟨(p,q),hp,rfl⟩,by rintro ⟨⟨p,r⟩,hp,rfl⟩; exact ⟨p,hp⟩⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace A hc

theorem closed_front (hs : Continuous S) : IsClosed (C.front S) :=
  (C.closed_cone S hs).sdiff (C.open_future S)

theorem present [Nonempty P] (hs : Continuous S) : (C.front S).Nonempty := by
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hs.snd.continuousOn
  refine ⟨S p,⟨p,C.refl _⟩,?_⟩
  rintro ⟨q,hq⟩
  exact (C.time hq).not_ge (hp (mem_univ q))

omit [TopologicalSpace P] [CompactSpace P] in
/-- If a vertical line passes from outside the closed future to the
chronological future, connectedness puts a front point on the line. -/
theorem crossing (hc : IsClosed (C.cone S)) (x : X) (s t : ℝ)
    (hs : (x,s) ∉ C.cone S) (ht : (x,t) ∈ C.future S) :
    x ∈ Prod.fst '' C.front S := by
  let f : ℝ → Event X := fun r => (x,r)
  have hf : Continuous f := by unfold f; fun_prop
  by_contra h
  have dis : Disjoint (f ⁻¹' (C.cone S)ᶜ) (f ⁻¹' C.future S) := by
    apply Set.disjoint_left.mpr
    rintro r hr ⟨p,hp⟩
    exact hr ⟨p,C.causal hp⟩
  have cover : univ ⊆ (f ⁻¹' (C.cone S)ᶜ) ∪ (f ⁻¹' C.future S) := by
    intro r _
    by_cases hq : f r ∈ C.cone S
    · exact Or.inr (by_contra fun hn => h ⟨f r,⟨hq,hn⟩,rfl⟩)
    exact Or.inl hq
  have all := isPreconnected_univ.subset_left_of_subset_union
    (hc.isOpen_compl.preimage hf) ((C.open_future S).preimage hf)
    dis cover ⟨s,mem_univ _,hs⟩
  exact Set.disjoint_left.mp dis (all (mem_univ t)) ht

theorem projection (hs : Continuous S) : IsOpen (Prod.fst '' C.front S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨x,t⟩,hx,rfl⟩
  have lo : (x,t-1) ∉ C.cone S := fun he =>
    hx.2 (C.pushup S he (C.vertical x (by simp)))
  have hi : (x,t+1) ∈ C.future S := C.pushup S hx.1 (C.vertical x (by simp))
  have hc := C.closed_cone S hs
  have a := (hc.isOpen_compl.preimage
    (continuous_id.prodMk (continuous_const (y:=t-1)))).mem_nhds (x:=x) lo
  have b := ((C.open_future S).preimage
    (continuous_id.prodMk (continuous_const (y:=t+1)))).mem_nhds (x:=x) hi
  exact mem_of_superset (inter_mem a b) fun y hy =>
    C.crossing S hc y _ _ hy.1 hy.2
end Causality
end FromAxioms.CauchyFront
