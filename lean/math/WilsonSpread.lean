import math.WilsonSeparation

/-!
# Growth from a marked support in two signed gases

A new support must meet the current difference of the excluded sets.
Each such support is active in at least one of the two configurations.
An empty step leaves the union unchanged and adds one site to the
intersection. The crossing cost counts only the supports actually used.
-/

set_option autoImplicit false

namespace Theory.WilsonPacking
noncomputable section
open Finset
open scoped Classical

variable {I X : Type*} [DecidableEq I] [DecidableEq X]
  {S A : I → Finset X} {D E : Finset X} {b c : Finset I}

variable {f g u v : I → ℂ} {T H : Finset X} {i : I} {x : X}

open Real
variable {L : I → ℕ} {k : ℕ} {a w τ : ℝ}


def emits (S A : I → Finset X) (D E : Finset X) (u v : I → ℂ)
    (T : Finset X) (i : I) :=
  live S A D T u i ≠ 0 ∨ live S A E T v i ≠ 0

section
omit [DecidableEq I]
inductive Spread (S : I → Finset X) (L : I → ℕ) (root : I → Prop)
    (next : Finset X → I → Prop) : Finset X → Finset X → ℕ → Prop
  | start {j : I} (h : root j) : Spread S L root next (S j) ∅ (L j)
  | switch {Y Z m} (h : Spread S L root next Y Z m) : Spread S L root next Z Y m
  | skip {Y Z m y} (h : Spread S L root next Y Z m) (u : y ∈ Y) (v : y ∉ Z) :
      Spread S L root next Y (insert y Z) m
  | add {Y Z m y j} (h : Spread S L root next Y Z m) (u : y ∈ Y) (v : y ∉ Z)
      (z : y ∈ S j) (l : next Z j) :
      Spread S L root next Y (Z ∪ S j) (m + L j)
end

variable {root : I → Prop} {next : Finset X → I → Prop}

omit [DecidableEq I] in
theorem Spread.reach (p : Spread S L root next H T k) {ρ : X → ℕ} {R : ℕ}
    (o : ∀ i, root i → ∀ y ∈ S i, ρ y ≤ L i * R)
    (h : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, ρ y ≤ ρ x + L i * R) :
    ∀ y ∈ H ∪ T, ρ y ≤ k * R := by
  induction p with
  | start v => simpa using o _ v
  | switch _ ih => rw [union_comm]; exact ih
  | skip _ hx _ ih =>
    rw [union_insert,insert_eq_of_mem (mem_union_left _ hx)]
    exact ih
  | @add H T k x i _ hx _ y _ ih =>
    rw [← union_assoc,Nat.add_mul]
    intro z t
    rcases mem_union.mp t with u|u
    · exact (ih z u).trans (Nat.le_add_right ..)
    exact (h i x y z u).trans (Nat.add_le_add_right (ih x (mem_union_left _ hx)) _)

omit [DecidableEq I] in
theorem Spread.volume (p : Spread S L root next H T k) {C : ℕ}
    (h : ∀ i, (S i).card ≤ L i * C) : (H ∪ T).card ≤ k * C := by
  induction p with
  | start v => simpa using h _
  | switch _ ih => rw [union_comm]; exact ih
  | skip _ hx _ ih =>
    rw [union_insert,insert_eq_of_mem (mem_union_left _ hx)]
    exact ih
  | add _ _ _ _ _ ih =>
    rw [← union_assoc,Nat.add_mul]
    exact (card_union_le ..).trans (Nat.add_le_add ih (h _))

def price (a τ : ℝ) (H T : Finset X) (k : ℕ) :=
  exp (a*k - τ*(H ∩ T).card)

omit [DecidableEq I] in
theorem price_skip (y : x ∈ H) (z : x ∉ T) :
    price a τ H (insert x T) k = exp (-τ) * price a τ H T k := by
  rw [price,price,inter_insert_of_mem y,card_insert_of_notMem
    (fun w => z (mem_inter.mp w).2),← exp_add,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

omit [DecidableEq I] in
theorem price_step (e : 0 ≤ τ) (B : Finset X) (m : ℕ) :
    price a τ H (T ∪ B) (k+m) ≤ exp (a*m) * price a τ H T k := by
  rw [price,price,← exp_add,exp_le_exp,Nat.cast_add]
  have v : ((H ∩ T).card : ℝ) ≤ ((H ∩ (T ∪ B)).card : ℝ) := by
    exact_mod_cast card_le_card (inter_subset_inter_left subset_union_left)
  linarith only [mul_le_mul_of_nonneg_left v e]


def contained (Z : Set X) (H T : Finset X) := ∀ y ∈ H ∪ T, y ∈ Z

omit [DecidableEq I] in
theorem Spread.cross (p : Spread S L root next H T k) {ρ : X → ℕ} {R n : ℕ}
    (o : ∀ i, root i → ∀ y ∈ S i, ρ y ≤ L i * R)
    (h : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, ρ y ≤ ρ x + L i * R)
    (z : 0 < R) (t : ¬contained {x | ρ x < n*R} H T) :
    n ≤ k := by
  by_contra! r
  apply t
  exact fun y a => lt_of_le_of_lt (p.reach o h y a) (Nat.mul_lt_mul_of_pos_right r z)

omit [DecidableEq I] in
theorem Spread.price_bound (p : Spread S L root next H T k) {C : ℕ}
    (h : ∀ i, (S i).card ≤ L i * C) (z : 0 ≤ τ) :
    exp ((a - τ*C)*k) ≤ price a τ H T k := by
  rw [price,exp_le_exp]
  have v : ((H ∩ T).card : ℝ) ≤ k * (C : ℝ) := by
    exact_mod_cast (card_le_card (show H ∩ T ⊆ H ∪ T from inter_subset_left.trans
      subset_union_left)).trans (p.volume h)
  linarith only [mul_le_mul_of_nonneg_left v z]


end
end Theory.WilsonPacking
