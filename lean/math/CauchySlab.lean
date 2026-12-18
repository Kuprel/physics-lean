import math.CauchyDiamonds

/-!
# Compact causal shadows of a Cauchy time function

The compactness assertion is deduced from Cauchy crossing, in both
time directions. No bound on a coordinate speed at infinity is used.
-/
namespace Theory.CauchyEvolution
noncomputable section
open CausalPatches Set Filter Topology

structure Slicing (M : Type) [MetricSpace M] where
  t : M → ℝ
  time : Continuous t
  J : M → M → Prop
  refl : ∀ p, J p p
  level : ℝ → Section J
  above : ∀ s p, p ∈ (level s).F ↔ s ≤ t p
  below : ∀ s p, p ∈ (level s).G ↔ t p ≤ s

variable {M : Type} [MetricSpace M]

namespace Slicing
variable (S : Slicing M) {p q r : M} {a s : ℝ}

theorem trans (h : S.J p q) (k : S.J q r) : S.J p r :=
  (S.level 0).trans h k

theorem ordered (h : S.J p q) : S.t p ≤ S.t q :=
  (S.above _ _).mp ((S.level _).up ((S.above _ _).mpr le_rfl) h)

theorem equal_time (h : S.J p q) (e : S.t p = S.t q) : p = q :=
  (S.level (S.t p)).acausal ⟨(S.above _ _).mpr le_rfl,(S.below _ _).mpr le_rfl⟩
    ⟨(S.above _ _).mpr e.le,(S.below _ _).mpr e.ge⟩ h

/-- All causal predecessors between the vertex and the given slice,
with the time direction chosen from their relative positions. -/
def shadow (a : ℝ) (p : M) := {q | (a ≤ S.t q ∧ S.J q p) ∨ (S.t q ≤ a ∧ S.J p q)}

theorem self (a p) : p ∈ S.shadow a p :=
  (le_total a (S.t p)).imp (fun h => ⟨h,S.refl p⟩) (fun h => ⟨h,S.refl p⟩)

theorem between (h : q ∈ S.shadow a p) : S.t q ∈ uIcc a (S.t p) :=
  mem_uIcc.mpr (h.imp (fun k => ⟨k.1,S.ordered k.2⟩) (fun k => ⟨S.ordered k.2,k.1⟩))

theorem diagonal (h : q ∈ S.shadow a p) (e : S.t q = S.t p) : q = p := by
  rcases h with h|h
  · exact S.equal_time h.2 e
  · exact (S.equal_time h.2 e.symm).symm

theorem base_eq (h : q ∈ S.shadow a p) (e : S.t p = a) : q = p := by
  have ht := S.between h
  rw [← e,uIcc_self,mem_singleton_iff] at ht
  exact S.diagonal h ht

theorem nested (h : q ∈ S.shadow a p) : S.shadow a q ⊆ S.shadow a p := by
  intro r k
  rcases h with h|h <;> rcases k with k|k
  · exact Or.inl ⟨k.1,S.trans k.2 h.2⟩
  · have e := S.equal_time k.2 ((S.ordered k.2).antisymm (k.1.trans h.1))
    exact e ▸ Or.inl h
  · have e := S.equal_time k.2 ((S.ordered k.2).antisymm (h.1.trans k.1))
    exact e.symm ▸ Or.inr h
  · exact Or.inr ⟨k.1,S.trans h.2 k.2⟩

theorem shorter (h : s ∈ uIcc a (S.t p)) : S.shadow s p ⊆ S.shadow a p := by
  intro q k
  rcases mem_uIcc.mp h with h|h <;> rcases k with k|k
  · exact Or.inl ⟨h.1.trans k.1,k.2⟩
  · have e := S.equal_time k.2 ((S.ordered k.2).antisymm (k.1.trans h.2))
    rw [← e]
    exact S.self _ _
  · have e := S.equal_time k.2 ((S.ordered k.2).antisymm (h.1.trans k.1))
    rw [e]
    exact S.self _ _
  · exact Or.inr ⟨k.1.trans h.2,k.2⟩

theorem compact_graph (a) {K : Set M} (hk : IsCompact K) :
    IsCompact {z : M × M | z.1 ∈ S.shadow a z.2 ∧ z.2 ∈ K} := by
  convert ((S.level a).truncated hk).union ((S.level a).reverse.truncated hk) using 1
  ext z
  simp only [shadow,pairs,mem_ofPred_eq,mem_union,Section.reverse,rev,S.above,S.below]
  tauto

theorem compact (a p) : IsCompact (S.shadow a p) := by
  convert (S.compact_graph a (isCompact_singleton (x:=p))).image continuous_fst using 1
  ext q
  constructor
  · exact fun h => ⟨(q,p),⟨h,rfl⟩,rfl⟩
  rintro ⟨⟨x,y⟩,⟨h,e⟩,rfl⟩
  exact (show y = p from e) ▸ h

end Slicing

end
end Theory.CauchyEvolution
