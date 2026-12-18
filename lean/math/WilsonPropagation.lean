import math.WilsonJoint

/-!
# Propagation of a boundary estimate through the signed gas

Only exclusions grown from an active marked support and reaching
the region of disagreement need to be estimated. All intermediate
sums remain signed, including when they vanish.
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


omit [DecidableEq I] in
theorem free_bound (D : Finset X) (x : X) : ‖free D x‖ ≤ 1 := by
  unfold free
  split <;> simp

variable [Fintype X]

theorem propagate (l : GasData S A f) (r : GasData S A g)
    (j : 0 ≤ τ) (m : exp (-τ)+w ≤ 1)
    (t : ∀ x, Joint L a w (visit S f x) (visit S g x))
    (q : Boundary S A D E f g root L Z a τ B) (p : 0 ≤ B)
    (e : ∀ x ∈ Z, x ∈ D ↔ x ∈ E) (u : ∀ i, (∀ x ∈ S i, x ∈ Z) → f i = g i) :
    ∀ H T k, Spread S L root (emits S A D E f g) H T k →
      ‖minor (sector S A D f) (sector S A E g) H T‖ ≤ B * price a τ H T k := by
  apply exclusion_induction
  · intro H T ih k v
    rw [minor_flip,norm_neg,price,inter_comm]
    exact ih k v.switch
  · intro H k _
    rw [minor,mul_comm (sector S A D f H),sub_self,norm_zero]
    exact mul_nonneg p (exp_pos _).le
  intro H T x hx tx ih k s
  by_cases h : contained Z H T
  · have z := e x (h x (mem_union_left _ hx))
    have y := minor_recursion l.inside l.occupied l.paid r.paid (l.finite x) (r.finite x) z H tx
    rw [y.2]
    have d : 0 ≤ B * price a τ H T k := mul_nonneg p (exp_pos _).le
    have v := ih _ (ssubset_insert tx) _ (s.skip hx tx)
    rw [price_skip hx tx,mul_left_comm] at v
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    apply (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (free_bound D x)).trans v)
      ((t x).bound d (joint_row q p j hx tx s e u ih))).trans
    rw [← add_mul]
    exact mul_le_of_le_one_left d m
  exact (minor_envelope ..).trans (q _ _ _ s h)


variable {C : ℝ}

theorem marked_propagation (l : GasData S A f) (r : GasData S A g)
    (j : 0 ≤ τ) (m : exp (-τ)+w ≤ 1)
    (t : ∀ x, Joint L a w (visit S f x) (visit S g x))
    (h : Joint L a C u v) (c : 0 ≤ a)
    (q : Boundary S A D E f g (emits S A D E u v ∅) L Z a τ B) (p : 0 ≤ B)
    (e : ∀ x ∈ Z, x ∈ D ↔ x ∈ E) (y : ∀ i, (∀ x ∈ S i, x ∈ Z) → f i = g i ∧ u i = v i) :
    ‖sector S A D f ∅ * (∑' b, inserted S A E g v b) -
      sector S A E g ∅ * (∑' b, inserted S A D f u b)‖ ≤ C * B := by
  have d := h.left.absolute c
  have b := h.right.absolute c
  have u' := marginal_series l.inside l.occupied l.paid d D ∅
  have v' := marginal_series r.inside r.occupied r.paid b E ∅
  simp only [empty_union] at u' v'
  rw [inserted_marginal l.inside l.occupied l.paid d,inserted_marginal r.inside r.occupied r.paid b,
    ← tsum_mul_left,← tsum_mul_left,← (v'.mul_left _).tsum_sub (u'.mul_left _)]
  apply h.bound p
  intro i
  by_cases k : emits S A D E u v ∅ i
  · have s : Spread S L (emits S A D E u v ∅) (emits S A D E f g) ∅ (S i) (L i) :=
      (Spread.start k).switch
    have w : joint L a u v i * B =
        max ‖u i‖ ‖v i‖ * (B * price a τ ∅ (S i) (L i)) := by
      simp [joint,price]
      ring
    rw [w]
    apply mixed_bound _ _ _ _ ((live_bound ..).trans (le_max_left ..))
      ((live_bound ..).trans (le_max_right ..))
    by_cases a : contained Z ∅ (S i)
    · have z (x) (k : x ∈ S i) := a x (mem_union_right _ k)
      exact Or.inl ⟨live_eq (fun x u => e x (z x u)) (y i z).2,
        propagate l r j m t q p e (fun i v => (y i v).1) _ _ _ s⟩
    exact Or.inr (q _ _ _ s a)
  unfold emits at k
  push Not at k
  simp only [k.1,k.2,zero_mul,mul_zero,sub_zero,norm_zero]
  exact mul_nonneg (joint_pos _) p


/-- A large change requires a pair of connected exclusions reaching
a disagreement with a large product of relative signed sums. -/
theorem crossing_witness (l : GasData S A f) (r : GasData S A g)
    (j : 0 ≤ τ) (m : exp (-τ)+w ≤ 1)
    (t : ∀ x, Joint L a w (visit S f x) (visit S g x))
    (h : Joint L a C u v) (c : 0 ≤ a)
    (p : 0 ≤ B) (e : ∀ x ∈ Z, x ∈ D ↔ x ∈ E)
    (y : ∀ i, (∀ x ∈ S i, x ∈ Z) → f i = g i ∧ u i = v i)
    (d : sector S A D f ∅ ≠ 0) (b : sector S A E g ∅ ≠ 0)
    (z : C * B < ‖signal S A E g v - signal S A D f u‖) :
    ∃ H T k, Spread S L (emits S A D E u v ∅) (emits S A D E f g) H T k ∧
      ¬contained Z H T ∧
      B * price a τ H T k <
        envelope (sector S A D f) (sector S A E g) H T /
          (‖sector S A D f ∅‖ * ‖sector S A E g ∅‖) := by
  by_contra! g'
  have n := mul_pos (norm_pos_iff.mpr d) (norm_pos_iff.mpr b)
  have q : Boundary S A D E f g (emits S A D E u v ∅) L Z a τ
      (B * (‖sector S A D f ∅‖ * ‖sector S A E g ∅‖)) := by
    intro H T k s a
    apply ((div_le_iff₀ n).mp (g' H T k s a)).trans_eq
    ring
  have k := marked_propagation l r j m t h c q (mul_nonneg p n.le) e y
  rw [signal,signal,div_sub_div _ _ b d,norm_div,norm_mul] at z
  apply not_le_of_gt z
  rw [mul_comm ‖sector S A E g ∅‖,div_le_iff₀ n,mul_comm _ (sector S A D f ∅),
    mul_assoc C B]
  exact k


end
end Theory.WilsonPacking
