import math.WilsonRecursion

/-!
# Exact locality after summing all disjoint spectators

Each recursion step excludes a new site on one side of a pair.
A common region with no active crossing support isolates every
insertion it contains. Exterior activities may have arbitrary signs.
-/

set_option autoImplicit false

namespace Theory.WilsonPacking
noncomputable section
open Finset
open scoped Classical

variable {I X : Type*} [DecidableEq I] [DecidableEq X]
  {S A : I → Finset X} {D E : Finset X} {b c : Finset I}

variable {f g u v : I → ℂ} {T H : Finset X} {i : I} {x : X}


section

variable [Fintype X]

omit [DecidableEq I] in
theorem exclusion_induction (P : Finset X → Finset X → Prop)
    (flip : ∀ H T, P H T → P T H) (same : ∀ H, P H H)
    (step : ∀ H T, ∀ x ∈ H, x ∉ T → (∀ J, T ⊂ J → P H J) → P H T) :
    ∀ H T, P H T := by
  suffices a : ∀ k : ℕ, ∀ H T : Finset X, Hᶜ.card + Tᶜ.card ≤ k → P H T from
    fun H T => a _ H T le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have branch (H T : Finset X) (q : Hᶜ.card + Tᶜ.card ≤ k) (m : ¬H ⊆ T) : P H T := by
      obtain ⟨x,y,z⟩ := not_subset.mp m
      apply step H T x y z
      intro J r
      have t := card_lt_card (compl_ssubset_compl.mpr r)
      exact ih (Hᶜ.card + Jᶜ.card) (by omega) H J le_rfl
    intro H T u
    by_cases h : H ⊆ T
    · by_cases e : T ⊆ H
      · rw [Subset.antisymm h e]
        apply same
      apply flip
      exact branch T H (by omega) e
    exact branch H T u h

end

structure GasData (S A : I → Finset X) (f : I → ℂ) : Prop where
  inside : ∀ i, A i ⊆ S i
  occupied : ∀ i, (A i).Nonempty
  paid : Paid A (fun i => ‖f i‖)
  finite : ∀ x, Summable (fun i => ‖visit S f x i‖)

def ClosedAt (S A : I → Finset X) (D : Finset X) (f : I → ℂ) (Z : Set X) :=
  ∀ i, ∀ x ∈ S i, x ∈ Z → live S A D ∅ f i ≠ 0 → ∀ y ∈ S i, y ∈ Z

def Within (Z : Set X) (H T : Finset X) := ∀ x, x ∉ Z → (x ∈ H ↔ x ∈ T)

omit [DecidableEq I] in
theorem live_of_live (l : live S A D T (visit S f x) i ≠ 0) :
    x ∈ S i ∧ live S A D ∅ f i ≠ 0 := by
  by_cases h : Fits S A D T i
  · rw [live,ite_eq_left h] at l
    have e : Fits S A D ∅ i := ⟨disjoint_empty_right _,h.2⟩
    rw [live,ite_eq_left e]
    by_cases m : x ∈ S i
    · exact ⟨m,by simpa [visit,m] using l⟩
    simp [visit,m] at l
  simp [live,h] at l

omit [DecidableEq I] in
theorem split_off (l : live S A D T (visit S f x) i = 0)
    (r : live S A E T (visit S g x) i = 0) :
    splitRow S A D E T f g x H i = 0 := by simp [splitRow,row,l,r]

omit [DecidableEq I] [DecidableEq X] in
theorem minor_flip (P Q : Finset X → ℂ) (H T : Finset X) :
    minor P Q T H = -minor P Q H T := by unfold minor; ring


variable {Z : Set X}

theorem closed_minor [Fintype X] (a : GasData S A f) (b : GasData S A g)
    (l : ClosedAt S A D f Z) (r : ClosedAt S A E g Z)
    (e : ∀ x ∈ Z, x ∈ D ↔ x ∈ E)
    (q : ∀ i, (∀ x ∈ S i, x ∈ Z) → f i = g i) :
    ∀ H T, Within Z H T → minor (sector S A D f) (sector S A E g) H T = 0 := by
  apply exclusion_induction
  · intro H T k h
    rw [minor_flip,k (fun x g => (h x g).symm),neg_zero]
  · intro H _
    simp [minor,mul_comm]
  intro H T x hx tx ih y
  have m : x ∈ Z := by_contra fun v => tx ((y x v).mp hx)
  have s := minor_recursion a.inside a.occupied a.paid b.paid
    (a.finite x) (b.finite x) (e x m) H tx
  have j : Within Z H (insert x T) := by
    intro z h
    have k : z ≠ x := by rintro rfl; exact h m
    simpa [k] using y z h
  rw [s.2,ih _ (ssubset_insert tx) j,mul_zero,zero_add]
  suffices w : ∀ i, splitRow S A D E T f g x H i = 0 by simp [w]
  intro i
  by_cases t : x ∈ S i ∧ ∀ z ∈ S i, z ∈ Z
  · have u : T ⊂ T ∪ S i := ssubset_iff_of_subset subset_union_left |>.mpr
      ⟨x,mem_union_right _ t.1,tx⟩
    have v : Within Z H (T ∪ S i) := by
      intro z h
      have w : z ∉ S i := fun h' => h (t.2 z h')
      simpa [w] using y z h
    rw [split_close (fun z h => e z (t.2 z h)) (q i t.2),ih _ u v,mul_zero]
  apply split_off
  · by_contra h
    obtain ⟨z,w⟩ := live_of_live h
    exact t ⟨z,l i x z m w⟩
  by_contra h
  obtain ⟨z,w⟩ := live_of_live h
  exact t ⟨z,r i x z m w⟩



omit [DecidableEq I] in
theorem live_eq (m : ∀ y ∈ S i, y ∈ D ↔ y ∈ E) (e : u i = v i) :
    live S A D T u i = live S A E T v i := by
  have z : S i ∩ D = S i ∩ E := by
    ext y
    by_cases q : y ∈ S i
    · simp [q,m y q]
    simp [q]
  have b : Fits S A E T i ↔ Fits S A D T i := by simp [Fits,z]
  by_cases a : Fits S A E T i
  · rw [live,live,ite_eq_left (b.mp a),ite_eq_left a,e]
  rw [live,live,ite_eq_right (mt b.mpr a),ite_eq_right a]

def signal (S A : I → Finset X) (D : Finset X) (f u : I → ℂ) :=
  (∑' b, inserted S A D f u b) / sector S A D f ∅

theorem separated_signal [Fintype X] (a : GasData S A f) (b : GasData S A g)
    (l : ClosedAt S A D f Z) (r : ClosedAt S A E g Z)
    (e : ∀ x ∈ Z, x ∈ D ↔ x ∈ E)
    (q : ∀ i, (∀ x ∈ S i, x ∈ Z) → f i = g i ∧ u i = v i)
    (t : ∀ i, live S A D ∅ u i ≠ 0 ∨ live S A E ∅ v i ≠ 0 → ∀ x ∈ S i, x ∈ Z)
    (p : Summable (fun i => ‖u i‖)) (s : Summable (fun i => ‖v i‖))
    (h : sector S A D f ∅ ≠ 0) (j : sector S A E g ∅ ≠ 0) :
    signal S A D f u = signal S A E g v := by
  rw [signal,signal,div_eq_div_iff h j,inserted_marginal a.inside a.occupied a.paid p,
    inserted_marginal b.inside b.occupied b.paid s,← tsum_mul_right,← tsum_mul_right]
  apply tsum_congr
  intro i
  by_cases w : live S A D ∅ u i ≠ 0 ∨ live S A E ∅ v i ≠ 0
  · have m := t i w
    have c : Within Z (S i) ∅ := by
      intro x y
      simp [show x ∉ S i from fun z => y (m x z)]
    have v := closed_minor a b l r e (fun i u => (q i u).1) _ _ c
    rw [minor,sub_eq_zero] at v
    rw [live_eq (fun y z => e y (m y z)) (q i m).2,mul_assoc,mul_assoc,v]
  push Not at w
  simp [w.1,w.2]


end
end Theory.WilsonPacking
