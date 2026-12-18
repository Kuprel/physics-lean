import math.WilsonSpread

/-!
# A common majorant for two signed recursions

One envelope controls both sets of coefficients. In particular
comparing the two configurations does not double the local budget.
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


def joint (L : I → ℕ) (a : ℝ) (u v : I → ℂ) (i : I) :=
  exp (a * L i) * max ‖u i‖ ‖v i‖

def Joint (L : I → ℕ) (a w : ℝ) (u v : I → ℂ) :=
  Summable (joint L a u v) ∧ (∑' i, joint L a u v i) ≤ w

omit [DecidableEq I] in
theorem joint_pos : 0 ≤ joint L a u v := fun _ =>
  mul_nonneg (exp_pos _).le (le_max_of_le_left (norm_nonneg _))

omit [DecidableEq I] in
theorem Joint.left (p : Joint L a w u v) : Weighted L a w u := by
  have k : bill L a u ≤ joint L a u v := fun i =>
    mul_le_mul_of_nonneg_left (le_max_left ..) (exp_pos _).le
  have t := p.1.of_nonneg_of_le bill_pos k
  exact ⟨t,(t.tsum_le_tsum k p.1).trans p.2⟩

omit [DecidableEq I] in
theorem Joint.right (p : Joint L a w u v) : Weighted L a w v := by
  have y : joint L a u v = joint L a v u := funext fun _ => by simp [joint,max_comm]
  rw [Joint,y] at p
  exact Joint.left p

omit [DecidableEq I] in
theorem Joint.bound (p : Joint L a w u v) (z : 0 ≤ B) {F : I → ℂ}
    (e : ∀ i, ‖F i‖ ≤ joint L a u v i * B) : ‖∑' i, F i‖ ≤ w * B := by
  have s := p.1.mul_right B
  have y := s.of_nonneg_of_le (fun i => norm_nonneg (F i)) e
  apply (norm_tsum_le_tsum_norm y).trans
  apply (y.tsum_le_tsum e s).trans
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right p.2 z

def envelope (P Q : Finset X → ℂ) (H T : Finset X) :=
  ‖P H‖ * ‖Q T‖ + ‖Q H‖ * ‖P T‖

omit [DecidableEq I] [DecidableEq X] in
theorem minor_envelope (P Q : Finset X → ℂ) (H T : Finset X) :
    ‖minor P Q H T‖ ≤ envelope P Q H T := by
  apply (norm_sub_le _ _).trans
  simp [envelope]

omit [DecidableEq I] [DecidableEq X] in
theorem mixed_bound (P Q : Finset X → ℂ) (H T : Finset X) {z t : ℂ} {M : ℝ}
    (l : ‖z‖ ≤ M) (r : ‖t‖ ≤ M)
    (b : (z = t ∧ ‖minor P Q H T‖ ≤ B) ∨ envelope P Q H T ≤ B) :
    ‖P H * (t * Q T) - Q H * (z * P T)‖ ≤ M * B := by
  have n := (norm_nonneg z).trans l
  rcases b with ⟨rfl,b⟩|b
  · rw [show P H * (z * Q T) - Q H * (z * P T) = z * minor P Q H T by
      unfold minor; ring,norm_mul]
    exact mul_le_mul l b (norm_nonneg _) n
  apply (norm_sub_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left b n)
  simp only [norm_mul,envelope,mul_add]
  rw [mul_left_comm _ ‖t‖,mul_left_comm _ ‖z‖]
  gcongr


def Boundary (S A : I → Finset X) (D E : Finset X) (f g : I → ℂ)
    (root : I → Prop) (L : I → ℕ) (Z : Set X) (a τ B : ℝ) :=
  ∀ H T k, Spread S L root (emits S A D E f g) H T k → ¬contained Z H T →
    envelope (sector S A D f) (sector S A E g) H T ≤ B * price a τ H T k

omit [DecidableEq I] in
theorem joint_row (q : Boundary S A D E f g root L Z a τ B) (p : 0 ≤ B) (j : 0 ≤ τ)
    (y : x ∈ H) (z : x ∉ T) (s : Spread S L root (emits S A D E f g) H T k)
    (e : ∀ x ∈ Z, x ∈ D ↔ x ∈ E) (u : ∀ i, (∀ x ∈ S i, x ∈ Z) → f i = g i)
    (ih : ∀ J, T ⊂ J → ∀ m, Spread S L root (emits S A D E f g) H J m →
      ‖minor (sector S A D f) (sector S A E g) H J‖ ≤ B * price a τ H J m)
    (i : I) :
    ‖splitRow S A D E T f g x H i‖ ≤
      joint L a (visit S f x) (visit S g x) i * (B * price a τ H T k) := by
  by_cases h : x ∈ S i ∧ emits S A D E f g T i
  · have m := s.add y z h.1 h.2
    have w : T ⊂ T ∪ S i := (ssubset_iff_of_subset subset_union_left).mpr
      ⟨x,mem_union_right _ h.1,z⟩
    have l := ih _ w _ m
    let M := max ‖visit S f x i‖ ‖visit S g x i‖
    have b : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
    apply le_trans (b := M * (B * price a τ H (T ∪ S i) (k + L i)))
    · apply mixed_bound _ _ _ _ ((live_bound ..).trans (le_max_left ..))
        ((live_bound ..).trans (le_max_right ..))
      by_cases v : contained Z H (T ∪ S i)
      · have t (x) (a : x ∈ S i) := v x (mem_union_right _ (mem_union_right _ a))
        exact Or.inl ⟨live_eq (fun x a => e x (t x a)) (by simp [visit,u i t]),l⟩
      exact Or.inr (q _ _ _ m v)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (price_step j (S i) (L i)) p) b).trans
    change _ ≤ (exp _ * M) * _
    exact le_of_eq (by ring)
  have e₀ (D' : Finset X) (f' : I → ℂ)
      (a : live S A D' T f' i ≠ 0 → emits S A D E f g T i) :
      live S A D' T (visit S f' x) i = 0 := by
    by_contra m
    obtain ⟨r,_⟩ := live_of_live m
    exact h ⟨r,a (by simpa [live,visit,r] using m)⟩
  rw [split_off (e₀ D f Or.inl) (e₀ E g Or.inr),norm_zero]
  exact mul_nonneg (joint_pos _) (mul_nonneg p (exp_pos _).le)


end
end Theory.WilsonPacking
