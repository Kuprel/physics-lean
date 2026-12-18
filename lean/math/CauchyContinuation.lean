import math.CauchyDevelopment

/-!
# Continuation across a slice inside an open region
-/
namespace Theory.CauchyEvolution
noncomputable section
open CausalPatches Set Filter Topology

variable {M Y : Type} [MetricSpace M] {S : Slicing M} {P : Law M Y}
  {d : M → Y} {a s : ℝ} {p : M}

def Beyond (a s t : ℝ) := s = a ∨ (a < s ∧ s < t) ∨ (t < s ∧ s < a)

theorem Beyond.between {t} (h : Beyond a s t) : s ∈ uIcc a t := by
  rcases h with rfl|h|h
  · exact left_mem_uIcc
  · exact mem_uIcc.mpr (Or.inl ⟨h.1.le,h.2.le⟩)
  exact mem_uIcc.mpr (Or.inr ⟨h.1.le,h.2.le⟩)

theorem beyond_open (S : Slicing M) (a s : ℝ) :
    IsOpen {p | Beyond a s (S.t p)} := by
  refine isOpen_iff_mem_nhds.mpr fun p h => ?_
  rcases h with h|h|h
  · exact Eventually.of_forall fun _ => Or.inl h
  · exact ((S.time.tendsto p).eventually (lt_mem_nhds h.2)).mono
      fun _ l => Or.inr (Or.inl ⟨h.1,l⟩)
  exact ((S.time.tendsto p).eventually (gt_mem_nhds h.1)).mono
    fun _ l => Or.inr (Or.inr ⟨l,h.2⟩)

namespace Development
variable (D : Development S P a d)

theorem cross {O : Set M} (base : ∀ q ∈ O, S.t q = s → s = a ∨ q ∈ D.U)
    (hp : p ∈ S.domain s O) (ht : Beyond a s (S.t p)) :
    S.shadow a p ⊆ D.U ∪ (S.domain s O ∩ {q | Beyond a s (S.t q)}) := by
  intro q hq
  rcases ht with rfl|l|l
  · exact Or.inr ⟨S.domain_down hp hq,Or.inl rfl⟩
  · have e : a ≤ S.t q ∧ S.J q p := by
      rcases hq with k|k
      · exact k
      linarith [l.1,l.2,k.1,S.ordered k.2]
    rcases lt_or_ge s (S.t q) with h|h
    · exact Or.inr ⟨S.domain_down hp (Or.inl ⟨h.le,e.2⟩),Or.inr (Or.inl ⟨l.1,h⟩)⟩
    obtain ⟨r,hr,j,k⟩ := (S.level s).through ((S.below s q).mpr h)
      ((S.above s p).mpr l.2.le) e.2
    have f := (S.above _ _).mp hr.1
    have g := (S.below _ _).mp hr.2
    have u := (base r (hp (Or.inl ⟨f,k⟩)) (g.antisymm f)).resolve_left l.1.ne'
    exact Or.inl (D.down r u (Or.inl ⟨e.1,j⟩))
  have e : S.t q ≤ a ∧ S.J p q := by
    rcases hq with k|k
    · linarith [l.1,l.2,k.1,S.ordered k.2]
    exact k
  rcases lt_or_ge (S.t q) s with h|h
  · exact Or.inr ⟨S.domain_down hp (Or.inr ⟨h.le,e.2⟩),Or.inr (Or.inr ⟨h,l.2⟩)⟩
  obtain ⟨r,hr,j,k⟩ := (S.level s).through ((S.below s p).mpr l.1.le)
    ((S.above s q).mpr h) e.2
  have f := (S.above _ _).mp hr.1
  have g := (S.below _ _).mp hr.2
  have u := (base r (hp (Or.inr ⟨g,j⟩)) (g.antisymm f)).resolve_left l.2.ne
  exact Or.inl (D.down r u (Or.inr ⟨e.1,k⟩))

end Development

end
end Theory.CauchyEvolution
