import math.WilsonOmissions

/-!
# Paying for the remaining inventory of an omitted signed gas

Every cover still has to pay for each flag outside the omission.
One can bound the largest omission without summing over possible
subsets of the measured flags.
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

variable {Z : Set X} {root : I → Prop} {B : ℝ}
variable {C : ℕ} {δ : ℝ}


omit [DecidableEq I] in
theorem Covers.volume (q : Covers S A D b) (d : ∀ i, A i ⊆ S i)
    (h : ∀ i, (S i).card ≤ L i * C) :
    D.card ≤ total L b * C := by
  rw [← q.2,total,sum_mul]
  apply card_biUnion_le.trans
  exact sum_le_sum fun i _ => (card_le_card (d i)).trans (h i)

omit [DecidableEq I] in
theorem inventory_bound (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (bill L a f)) (v : ∀ i, (S i).card ≤ L i * C)
    (h : 0 ≤ δ) (z : δ*C ≤ a) (D : Finset X) :
    ‖∑' b, ordinary S A D f b‖ ≤ exp (-δ*D.card) := by
  have e := ordinary_weight d p q D
  have t : 0 ≤ a := (mul_nonneg h (Nat.cast_nonneg _)).trans z
  have s := e.absolute t
  apply (norm_tsum_le_tsum_norm s).trans
  apply le_trans (b := exp (-δ*D.card) * ∑' b, bill (total L) a (ordinary S A D f) b)
  · rw [← tsum_mul_left]
    apply s.tsum_le_tsum _ (e.1.mul_left _)
    intro b
    by_cases g : Covers S A D b
    · have u : (D.card : ℝ) ≤ total L b * (C:ℝ) := by exact_mod_cast g.volume d v
      rw [bill,← mul_assoc,← exp_add]
      apply le_mul_of_one_le_left (norm_nonneg _) (one_le_exp ?_)
      linarith only [mul_le_mul_of_nonneg_left u h,
        mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (total L b) : (0:ℝ) ≤ total L b)]
    simp [bill,ordinary,g]
  exact mul_le_of_le_one_right (exp_pos _).le e.2

omit [DecidableEq I] in
theorem omission_cost (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (bill L a f)) (v : ∀ i, (S i).card ≤ L i * C)
    (h : 0 ≤ δ) (z : δ*C ≤ a) {n : ℕ} (u : T.card ≤ k*C)
    (t : T ⊆ D) (w : ℝ) (b : 0 ≤ B) (j : B + δ*C ≤ w) :
    exp (-w*↑(max n k)) * ‖omitted S A D f T‖ ≤ exp (-B*n - δ*D.card) := by
  apply (mul_le_mul_of_nonneg_left (inventory_bound d p q v h z (D \ T)) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  have r : (T.card:ℝ) ≤ ↑(max n k) * (C:ℝ) := by
    exact_mod_cast u.trans (Nat.mul_le_mul_right _ (le_max_right n k))
  have s : ((D \ T).card:ℝ)+T.card = D.card := by exact_mod_cast card_sdiff_add_card_eq_card t
  have a : (n:ℝ) ≤ (↑(max n k) : ℝ) := by exact_mod_cast le_max_left n k
  linarith only [mul_le_mul_of_nonneg_right j (Nat.cast_nonneg (max n k) : (0:ℝ) ≤ ↑(max n k)),
    mul_le_mul_of_nonneg_left r h,mul_le_mul_of_nonneg_left a b,congrArg (δ * ·) s]


omit [DecidableEq I] in
theorem bad_weight (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (bill L a f)) (v : ∀ i, (S i).card ≤ L i * C)
    (h : 0 ≤ δ) (z : δ*C ≤ a) {n : ℕ} (u : T.card ≤ k*C)
    (t : T ⊆ D) (b : 0 ≤ B) (j : B + δ*C ≤ w) {g : ℝ}
    (l : g * exp (w*↑(max n k)) < ‖omitted S A D f T‖) :
    g < exp (-B*n) * exp (-δ*D.card) := by
  have e := omission_cost d p q v h z (n := n) u t w b j
  rw [neg_mul w,exp_neg,inv_mul_eq_div] at e
  rw [← exp_add,neg_mul δ,← sub_eq_add_neg]
  exact ((lt_div_iff₀' (exp_pos _)).mpr (by rwa [mul_comm])).trans_le e


end
end Theory.WilsonPacking
