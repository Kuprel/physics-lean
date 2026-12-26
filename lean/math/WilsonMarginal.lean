import math.WilsonExclusions

/-!
# Summation by the marked member and the unoccupied remainder

The remainder is a signed sum. Absolute estimates enter only to
justify changing the order of summation.
-/

set_option autoImplicit false

namespace Theory.WilsonPacking
noncomputable section
open Finset
open scoped Classical

variable {I X : Type*} [DecidableEq I] [DecidableEq X]
  {S A : I → Finset X} {D E : Finset X} {b c : Finset I}

variable {f g u v : I → ℂ} {T H : Finset X} {i : I} {x : X}


omit [DecidableEq X] in
def turn (i : I) : Equiv.Perm (Finset I) :=
  Function.Involutive.toPerm (fun b => if i ∈ b then b.erase i else insert i b) (by
    intro b
    by_cases h : i ∈ b <;> simp [h])

def derivative (S A : I → Finset X) (D T : Finset X) (f u : I → ℂ) (b : Finset I) :=
  if Outside S A D T b then marked b f u else 0

omit [DecidableEq I] in
theorem live_bound (S A : I → Finset X) (D T : Finset X) (u : I → ℂ) (i : I) :
    ‖live S A D T u i‖ ≤ ‖u i‖ := by
  unfold live
  split <;> simp

theorem marginal (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (fun i => ‖f i‖)) (r : Summable (fun i => ‖u i‖)) (D T : Finset X) :
    (∑' b, derivative S A D T f u b) =
      ∑' i, live S A D T u i * sector S A D f (T ∪ S i) := by
  let F (i : I) (b : Finset I) := live S A D T u i * entry S A D (T ∪ S i) f b
  let G (i : I) (b : Finset I) := F i (turn i b)
  have sum (b : Finset I) : derivative S A D T f u b = ∑' i, G i b := by
    have z (i) (h : i ∉ b) : G i b = 0 := by
      have e : turn i b = insert i b := ite_eq_right h
      have k : ¬Outside S A D (T ∪ S i) (insert i b) :=
        fun m => absent p d m (mem_insert_self ..)
      simp [G,F,e,entry,k]
    rw [tsum_eq_sum z]
    have y (i) (h : i ∈ b) : G i b =
        if Outside S A D T b then u i * ∏ j ∈ b.erase i, f j else 0 := by
      rw [active d h]
      have e : turn i b = b.erase i := ite_eq_left h
      rw [show G i b = F i (turn i b) from rfl,e]
    rw [sum_congr rfl y]
    by_cases h : Outside S A D T b <;> simp [derivative,marked,h]
  have a (i) := sector_series d p q D (T ∪ S i)
  have e (i) : (fun b => ‖G i b‖) =
      (fun b => ‖live S A D T u i‖ * ‖entry S A D (T ∪ S i) f b‖) ∘ turn i :=
    funext fun _ => norm_mul _ _
  have s : Summable (Function.uncurry G) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    constructor
    · intro i
      exact (e i).symm ▸ ((turn i).summable_iff.mpr ((a i).1.mul_left _))
    apply Summable.of_nonneg_of_le (fun i => tsum_nonneg fun _ => norm_nonneg _) _ r
    intro i
    change (∑' b, ‖G i b‖) ≤ ‖u i‖
    rw [e,Function.comp_def,tsum_mul_left,
      (turn i).tsum_eq (fun b => ‖entry S A D (T ∪ S i) f b‖)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (a i).2).trans (live_bound ..)
  simp_rw [sum]
  rw [s.tsum_comm]
  apply tsum_congr
  intro i
  rw [show G i = (fun b => F i (turn i b)) from rfl,(turn i).tsum_eq]
  exact tsum_mul_left


omit [DecidableEq I] in
theorem sector_bound (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (fun i => ‖f i‖)) (D T : Finset X) :
    ‖sector S A D f T‖ ≤ 1 := by
  obtain ⟨s,e⟩ := sector_series d p q D T
  exact (norm_tsum_le_tsum_norm s).trans e

omit [DecidableEq I] in
theorem marginal_series (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (fun i => ‖f i‖)) (r : Summable (fun i => ‖u i‖)) (D T : Finset X) :
    Summable (fun i => live S A D T u i * sector S A D f (T ∪ S i)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ r
  intro i
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (sector_bound d p q D _)).trans (live_bound ..)

theorem inserted_marginal (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (fun i => ‖f i‖)) (r : Summable (fun i => ‖u i‖)) (D : Finset X) :
    (∑' b, inserted S A D f u b) =
      ∑' i, live S A D ∅ u i * sector S A D f (S i) := by
  simpa only [derivative,outside_empty,inserted,empty_union] using marginal d p q r D ∅


end
end Theory.WilsonPacking
