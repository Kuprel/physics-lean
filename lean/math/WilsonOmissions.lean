import math.WilsonRestoration

/-!
# A large exclusion requires a large omission of actual flags

At the end of restoration the excluded sites all belong to the
flag set. Eligibility on the original configuration guarantees
that changing only the requested inventory is then exact.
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

variable {C : ℕ} {valid : Finset X → ℕ → Prop} {δ : ℝ}


def Eligible (S A : I → Finset X) (D : Finset X) (f : I → ℂ) :=
  ∀ i, f i ≠ 0 → S i ∩ D = A i

def omitted (S A : I → Finset X) (D : Finset X) (f : I → ℂ) (J : Finset X) :=
  ∑' b, ordinary S A (D \ J) f b

omit [DecidableEq I] in
theorem sector_omit (h : Eligible S A D f) (e : T ⊆ D) :
    sector S A D f T = omitted S A D f T := by
  apply tsum_congr
  intro b
  by_cases p : ∏ i ∈ b, f i = 0
  · simp [entry,ordinary,p]
  have a : Outside S A D T b ↔ Covers S A (D \ T) b := by
    refine ⟨And.left,fun r => ⟨r,?_⟩⟩
    intro i v
    apply disjoint_left.mpr
    intro x y u
    have g : x ∈ A i := by
      rw [← h i (prod_ne_zero_iff.mp p i v)]
      exact mem_inter.mpr ⟨y,e u⟩
    have m : x ∈ D \ T := r.2 ▸ (show x ∈ b.biUnion A from mem_biUnion.mpr ⟨i,v,g⟩)
    exact (mem_sdiff.mp m).2 u
  by_cases g : Outside S A D T b
  · rw [entry,ordinary,ite_eq_left g,ite_eq_left (a.mp g)]
  rw [entry,ordinary,ite_eq_right g,ite_eq_right (mt a.mpr g)]

omit [DecidableEq I] [DecidableEq X] in
theorem toll_lower (p : 0 ≤ τ) (δ : ℝ) (T : Finset X) (k : ℕ) :
    exp (δ*k) ≤ toll δ τ T k :=
  exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg p (Nat.cast_nonneg _)))

omit [DecidableEq I] [DecidableEq X] in
theorem toll_upper (p : 0 ≤ τ) (δ : ℝ) (h : T.card ≤ k * C) :
    toll δ τ T k ≤ exp ((δ + τ*C)*k) := by
  rw [toll,exp_le_exp]
  have y : (T.card : ℝ) ≤ (k : ℝ) * C := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_left y p]

theorem omission_witness (l : GasData S A f) (e : Eligible S A D f) (q : Allow S L valid)
    (v : ∀ i, (S i).card ≤ L i * C) (z : 0 ≤ τ) (p : δ+τ*C ≤ a) (d : 0 ≤ δ)
    (j : exp (-τ)+w ≤ 1) (r : ∀ x, Weighted L a w (visit S f x))
    (u : valid T k) (m : T.card ≤ k * C)
    (h : ‖sector S A D f ∅‖ * exp ((δ+τ*C)*k) < ‖sector S A D f T‖) :
    ∃ J n, J.Nonempty ∧ J ⊆ D ∧ valid J n ∧
      ‖sector S A D f ∅‖ * exp (δ*n) < ‖omitted S A D f J‖ := by
  by_contra! y
  apply not_le_of_gt h
  apply le_trans _ (mul_le_mul_of_nonneg_left (toll_upper z δ m) (norm_nonneg _))
  apply restore_bound l q v z p (norm_nonneg _) j r _ T k u
  intro J b n t
  apply le_trans _ (mul_le_mul_of_nonneg_left (toll_lower z δ J n) (norm_nonneg _))
  rcases J.eq_empty_or_nonempty with rfl|a
  · exact le_mul_of_one_le_right (norm_nonneg _) (one_le_exp (by positivity))
  rw [sector_omit e b]
  exact y J n a b t


omit [DecidableEq I] [DecidableEq X] in
theorem envelope_bound {P Q : Finset X → ℂ}
    (e : 0 < ‖P ∅‖) (y : 0 < ‖Q ∅‖) (d : ℝ)
    (a : ‖P H‖ ≤ ‖P ∅‖ * exp d) (b : ‖P T‖ ≤ ‖P ∅‖ * exp d)
    (c : ‖Q H‖ ≤ ‖Q ∅‖ * exp d) (g : ‖Q T‖ ≤ ‖Q ∅‖ * exp d) :
    envelope P Q H T / (‖P ∅‖ * ‖Q ∅‖) ≤ 2 * exp (2*d) := by
  rw [div_le_iff₀ (mul_pos e y),envelope,two_mul d,exp_add]
  apply (add_le_add (mul_le_mul a g (norm_nonneg _) (by positivity))
    (mul_le_mul c b (norm_nonneg _) (by positivity))).trans_eq
  ring


end
end Theory.WilsonPacking
