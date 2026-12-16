import FromAxioms.CausalPatches

/-!
# Causal links from compact local relations

Use a continuous curve for each causal pair. The local link relation
only has to capture subarcs contained in the chart. Its graph can, for
example, be defined by closed sign conditions on normal coordinates.
A last exit argument supplies the entry property in either orientation.
-/
namespace FromAxioms.CausalPatches
open Set
noncomputable section
variable {M : Type*} [MetricSpace M] {J : M → M → Prop}

def Arc (J : M → M → Prop) (c : ℝ → M) (a b : ℝ) : Prop :=
  ContinuousOn c (Icc a b) ∧
    ∀ s t, a ≤ s → s ≤ t → t ≤ b → J (c s) (c t)

def Paths (J : M → M → Prop) : Prop :=
  ∀ x y, J x y → ∃ c, Arc J c 0 1 ∧ c 0 = x ∧ c 1 = y

def rev (J : M → M → Prop) (x y : M) := J y x

theorem Arc.reverse {c : ℝ → M} {a b : ℝ} (h : Arc J c a b) :
    Arc (rev J) (fun t => c (a+b-t)) a b := by
  refine ⟨h.1.comp (f:=fun t => a+b-t) (by fun_prop) ?_,?_⟩
  · intro t ht
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  intro s t ha hs hb
  exact h.2 _ _ (by linarith) (by linarith) (by linarith)

theorem Paths.reverse (h : Paths J) : Paths (rev J) := by
  intro x y he
  obtain ⟨c,hc,h0,h1⟩ := h y x he
  exact ⟨_,hc.reverse,by simpa using h1,by simpa using h0⟩

structure LocalLink (J : M → M → Prop) where
  K : Set M
  compact : IsCompact K
  link : Set (M × M)
  edges : IsCompact link
  causal : ∀ {x y}, (x,y) ∈ link → J x y
  localArc : ∀ {a b c}, a ≤ b → Arc J c a b → MapsTo c (Icc a b) K → (c a,c b) ∈ link

namespace LocalLink
variable (P : LocalLink J)

def reverse : LocalLink (rev J) where
  K := P.K
  compact := P.compact
  link := Prod.swap '' P.link
  edges := P.edges.image continuous_swap
  causal := by
    rintro x y ⟨⟨u,v⟩,h,e⟩
    change (v,u) = (x,y) at e
    cases e
    exact P.causal h
  localArc := by
    intro a b c hab h hc
    have h' : Arc J (fun t => c (a+b-t)) a b := h.reverse
    have e := P.localArc hab h' (fun t ht => hc
      (show a+b-t ∈ Icc a b from ⟨by linarith [ht.2],by linarith [ht.1]⟩))
    exact ⟨_,e,by simp⟩

theorem last_entry (paths : Paths J) {x y : M} (j : J x y) (hi : y ∈ interior P.K) :
    (x,y) ∈ P.link ∨ ∃ z ∈ frontier P.K, J x z ∧ (z,y) ∈ P.link := by
  obtain ⟨c,h,h0,h1⟩ := paths x y j
  subst x y
  let L := Icc (0:ℝ) 1 ∩ c ⁻¹' (interior P.K)ᶜ
  have compact : IsCompact L := isCompact_Icc.of_isClosed_subset
    (h.1.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl)
    inter_subset_left
  by_cases hn : L.Nonempty
  · obtain ⟨s,⟨hs,hout⟩,last⟩ := compact.exists_isGreatest hn
    have lt : s < 1 := hs.2.lt_of_ne (by rintro rfl; exact hout hi)
    have after : Ioc s 1 ⊆ Icc (0:ℝ) 1 ∩ c ⁻¹' P.K := by
      intro t ht
      have he : t ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans ht.1.le,ht.2⟩
      exact ⟨he,interior_subset (s:=P.K) (by_contra fun hbad => ht.1.not_ge (last ⟨he,hbad⟩))⟩
    have hc := closure_minimal after
      (h.1.preimage_isClosed_of_isClosed isClosed_Icc P.compact.isClosed)
    rw [closure_Ioc lt.ne] at hc
    have hi' : c s ∈ P.K := (hc (left_mem_Icc.mpr hs.2)).2
    refine Or.inr ⟨c s,⟨subset_closure hi',hout⟩,h.2 0 s le_rfl hs.1 hs.2,?_⟩
    exact P.localArc hs.2 ⟨h.1.mono (Icc_subset_Icc_left hs.1),
      fun a b ha => h.2 a b (hs.1.trans ha)⟩ (fun t ht => (hc ht).2)
  exact Or.inl (P.localArc zero_le_one h (fun t ht =>
    interior_subset (by_contra fun he => hn ⟨t,ht,he⟩)))

def patch (paths : Paths J) : Patch J :=
  ⟨P.K,P.link,P.compact,P.edges,fun h => P.causal h,fun h he => P.last_entry paths h he⟩
end LocalLink
end
end FromAxioms.CausalPatches
