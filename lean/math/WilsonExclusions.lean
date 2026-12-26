import math.WilsonGasExchange

/-!
# Excluding sites from an exact gas of disjoint supports

An excluded region is already accounted for. Removing a label adds
its entire support to that region. The ordinary sum on the remainder
keeps the signs of all labels disjoint from it.
-/

set_option autoImplicit false

namespace Theory.WilsonPacking
noncomputable section
open Finset
open scoped Classical

variable {I X : Type*} [DecidableEq I] [DecidableEq X]
  {S A : I → Finset X} {D E : Finset X} {b c : Finset I}

variable {f g u v : I → ℂ} {T H : Finset X} {i : I} {x : X}


def Outside (S A : I → Finset X) (D T : Finset X) (b : Finset I) : Prop :=
  Covers S A (D \ T) b ∧ ∀ i ∈ b, Disjoint (S i) T

def Fits (S A : I → Finset X) (D T : Finset X) (i : I) : Prop :=
  Disjoint (S i) T ∧ S i ∩ D = A i

def entry (S A : I → Finset X) (D T : Finset X) (f : I → ℂ) (b : Finset I) :=
  if Outside S A D T b then ∏ i ∈ b, f i else 0

def sector (S A : I → Finset X) (D : Finset X) (f : I → ℂ) (T : Finset X) :=
  ∑' b, entry S A D T f b

omit [DecidableEq I] in
theorem outside_empty : Outside S A D ∅ b ↔ Covers S A D b := by simp [Outside]

omit [DecidableEq I] in
theorem sector_empty (S A : I → Finset X) (D : Finset X) (f : I → ℂ) :
    sector S A D f ∅ = ∑' b, ordinary S A D f b := by
  simp [sector,entry,ordinary,outside_empty]

omit [DecidableEq I] in
theorem Outside.exact (q : Outside S A D T b) (d : ∀ i, A i ⊆ S i) :
    Exact A (D \ T) b :=
  ⟨fun i h j g n => (q.1.1 h g n).mono (d i) (d j),q.1.2⟩

omit [DecidableEq I] in
theorem Outside.fits (q : Outside S A D T b) (d : ∀ i, A i ⊆ S i) (h : i ∈ b) :
    Fits S A D T i := by
  refine ⟨q.2 i h,?_⟩
  ext x
  rw [mem_inter]
  refine ⟨fun ⟨u,v⟩ => ?_,fun t => ⟨d i t,(mem_sdiff.mp ((q.exact d).within h t)).1⟩⟩
  have r : x ∈ D \ T := mem_sdiff.mpr ⟨v,disjoint_left.mp (q.2 i h) u⟩
  rw [← q.1.2] at r
  obtain ⟨j,g,z⟩ := mem_biUnion.mp r
  by_cases t : i = j
  · rwa [t]
  exact (disjoint_left.mp (q.1.1 h g t) u (d j z)).elim

theorem outside_erase (d : ∀ i, A i ⊆ S i) (h : i ∈ b) :
    Outside S A D T b ↔ Fits S A D T i ∧ Outside S A D (T ∪ S i) (b.erase i) := by
  constructor
  · intro v
    have t := v.fits d h
    refine ⟨t,⟨v.1.1.mono (by exact_mod_cast erase_subset i b),?_⟩,?_⟩
    · rw [((v.exact d).remove h).2,← t.2]
      ext
      simp only [mem_sdiff,mem_inter,mem_union]
      tauto
    intro j r
    obtain ⟨w,z⟩ := mem_erase.mp r
    exact disjoint_union_right.mpr ⟨v.2 j z,v.1.1 z h w⟩
  rintro ⟨w,⟨p,e⟩,l⟩
  have z (j) (g : j ∈ b.erase i) := disjoint_union_right.mp (l j g)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj k hk n
    by_cases t : j = i
    · subst j
      exact (z k (mem_erase.mpr ⟨n.symm,hk⟩)).2.symm
    have y := mem_erase.mpr ⟨t,(show j ∈ b from hj)⟩
    by_cases u : k = i
    · subst k
      exact (z j y).2
    exact p y (mem_erase.mpr ⟨u,hk⟩) n
  · rw [← insert_erase h,biUnion_insert,e,← w.2]
    ext x
    have : x ∈ S i → x ∉ T := fun h => disjoint_left.mp w.1 h
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  intro j r
  by_cases t : j = i
  · exact t.symm ▸ w.1
  exact (z j (mem_erase.mpr ⟨t,r⟩)).1


omit [DecidableEq I] in
theorem outside_skip (h : x ∉ D) :
    Outside S A D (insert x T) b ↔ Outside S A D T b ∧ ∀ i ∈ b, x ∉ S i := by
  have e : D \ insert x T = D \ T := by
    ext y
    by_cases z : y = x
    · simp [z,h]
    simp [z]
  simp only [Outside,e,disjoint_insert_right]
  grind

def live (S A : I → Finset X) (D T : Finset X) (f : I → ℂ) (i : I) :=
  if Fits S A D T i then f i else 0

theorem active (d : ∀ i, A i ⊆ S i) (h : i ∈ b) :
    (if Outside S A D T b then u i * ∏ j ∈ b.erase i, f j else 0) =
      live S A D T u i * entry S A D (T ∪ S i) f (b.erase i) := by
  simp only [live,entry,outside_erase d h]
  split_ifs <;> simp_all

omit [DecidableEq I] in
theorem absent (p : ∀ i, (A i).Nonempty) (d : ∀ i, A i ⊆ S i)
    (q : Outside S A D (T ∪ S i) b) : i ∉ b := by
  intro h
  obtain ⟨x,u⟩ := p i
  have z := d i u
  exact disjoint_left.mp (q.2 i h) z (mem_union_right _ z)

omit [DecidableEq I] in
theorem sector_series (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (fun i => ‖f i‖)) (D T : Finset X) :
    Summable (fun b => ‖entry S A D T f b‖) ∧
      (∑' b, ‖entry S A D T f b‖) ≤ 1 := by
  classical
  apply exact_series p (fun _ => norm_nonneg _) q (D := D \ T)
  intro b y
  unfold entry at y ⊢
  split
  next h => exact ⟨h.exact d,(norm_prod _ _).le⟩
  next h => exact (y (ite_eq_right h)).elim


end
end Theory.WilsonPacking
