import math.WilsonExchange

/-!
# A separating cut for pairs of configurations with small total support

An activity forbids at most its own radial span many cuts. The same
cut works for every ordered pair with the same union of activities.
-/

set_option autoImplicit false

namespace Theory.WilsonPacking
noncomputable section
open Finset
open scoped Classical

variable {I X : Type*} [DecidableEq I] [DecidableEq X]
  {S A : I → Finset X} {D E : Finset X} {b c : Finset I}

variable {ρ : X → ℕ} {R n : ℕ} {L : I → ℕ}


omit [DecidableEq X] in
def inside (S : I → Finset X) (ρ : X → ℕ) (t : ℕ) :=
  {i | ∃ x ∈ S i, ρ x ≤ t}

omit [DecidableEq I] [DecidableEq X] in
def forbidden (Q : Finset X) (ρ : X → ℕ) (m : ℕ) :=
  (range m).filter (fun t => (∃ x ∈ Q, ρ x ≤ t) ∧ ∃ y ∈ Q, t < ρ y)

omit [DecidableEq I] [DecidableEq X] in
theorem count_forbidden {Q : Finset X} {d : ℕ}
    (h : ∀ x ∈ Q, ∀ y ∈ Q, ρ y ≤ ρ x + d) (m : ℕ) :
    (forbidden Q ρ m).card ≤ d := by
  rcases Q.eq_empty_or_nonempty with rfl|b
  · simp [forbidden]
  obtain ⟨z,a,g⟩ := exists_min_image Q ρ b
  have e : forbidden Q ρ m ⊆ Ico (ρ z) (ρ z + d) := by
    intro t q
    obtain ⟨_,⟨x,r,u⟩,y,j,v⟩ := mem_filter.mp q
    exact mem_Ico.mpr ⟨(g x r).trans u,v.trans_le (h z a y j)⟩
  exact (card_le_card e).trans (by rw [Nat.card_Ico]; omega)

omit [DecidableEq I] [DecidableEq X] in
theorem find_cut (b : Finset I) (r : 0 < R)
    (h : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, ρ y ≤ ρ x + L i * R)
    (l : ∑ i ∈ b, L i < n) :
    ∃ t < n*R, Separates S b (inside S ρ t) {x | ρ x ≤ t} := by
  let F (i) := forbidden (S i) ρ (n*R)
  have e : (b.biUnion F).card < (range (n*R)).card := by
    rw [card_range]
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_le_of_lt (sum_le_sum (fun i _ => count_forbidden (h i) (n*R)))
    rw [← sum_mul]
    exact Nat.mul_lt_mul_of_pos_right l r
  obtain ⟨t,v,u⟩ := exists_mem_notMem_of_card_lt_card e
  refine ⟨t,mem_range.mp v,?_⟩
  intro i a x p
  refine ⟨fun d => ?_,fun g => ⟨x,p,g⟩⟩
  by_contra m
  exact u (mem_biUnion.mpr ⟨i,a,mem_filter.mpr ⟨v,d,x,p,lt_of_not_ge m⟩⟩)


omit [DecidableEq X] in
theorem select_cuts (n : ℕ) (r : 0 < R)
    (h : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, ρ y ≤ ρ x + L i * R) :
    ∃ p : Finset I → Set I, ∀ b c : Finset I,
      (∑ i ∈ b, L i) + (∑ i ∈ c, L i) < n →
      ∃ t < n*R, p (b ∪ c) = inside S ρ t ∧
        Separates S (b ∪ c) (p (b ∪ c)) {x | ρ x ≤ t} := by
  have y (b : Finset I) : ∃ P : Set I, (∑ i ∈ b, L i) < n →
      ∃ t < n*R, P = inside S ρ t ∧ Separates S b P {x | ρ x ≤ t} := by
    by_cases e : ∑ i ∈ b, L i < n
    · obtain ⟨t,g,f⟩ := find_cut b r h e
      exact ⟨inside S ρ t,fun _ => ⟨t,g,rfl,f⟩⟩
    exact ⟨∅,fun i => (e i).elim⟩
  choose p z using y
  refine ⟨p,fun b c l => z _ ?_⟩
  rw [← sum_union_inter] at l
  exact lt_of_le_of_lt (Nat.le_add_right _ _) l


end
end Theory.WilsonPacking
