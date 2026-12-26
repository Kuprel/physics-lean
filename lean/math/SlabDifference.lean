import Mathlib
import math.Irreducible

/-!
# Finite differences and rapidly decreasing tails

If the tail of a sequence after its first two entries is bounded
by a geometric progression, a high order difference is controlled
by its first two terms, up to an error bounded independently of
the order as long as order times ratio is at most one.
-/
namespace Theory.SlabDifference
noncomputable section
set_option autoImplicit false

open Filter Topology Real

def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, i => f i
  | n+1, f, i => diff n f i - diff n f (i+1)

variable {n i : ℕ} {f g : ℕ → ℝ} {B r : ℝ}

theorem shift (f : ℕ → ℝ) (k n i : ℕ) :
    diff n (fun j => f (j+k)) i = diff n f (i+k) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [diff,diff,ih,ih,Nat.add_right_comm i 1 k]

theorem subtraction (f g : ℕ → ℝ) (n i : ℕ) :
    diff n (fun j => f j-g j) i = diff n f i - diff n g i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [diff,diff,diff,ih,ih]; ring

theorem quotient (f : ℕ → ℝ) (b : ℝ) (n i : ℕ) :
    diff n (fun j => f j/b) i = diff n f i / b := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [diff,diff,ih,ih,sub_div]

theorem limit {X : Type*} {l : Filter X} {v : X → ℕ → ℝ}
    (h : ∀ i, Tendsto (fun x => v x i) l (𝓝 (f i))) (n i : ℕ) :
    Tendsto (fun x => diff n (v x) i) l (𝓝 (diff n f i)) := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih => exact (ih i).sub (ih (i+1))

theorem geometric (h : ∀ j, |f j| ≤ B*r^j) (n i : ℕ) :
    |diff n f i| ≤ B*r^i*(1+r)^n := by
  induction n generalizing i with
  | zero => simpa only [diff,pow_zero,mul_one] using h i
  | succ n ih =>
    rw [diff]
    refine (abs_sub _ _).trans ((add_le_add (ih i) (ih (i+1))).trans_eq ?_)
    rw [pow_succ,pow_succ]
    ring

theorem uniform (h : ∀ j, |f j - g j| ≤ B) (n : ℕ) :
    |diff n f 0 - diff n g 0| ≤ B*2^n := by
  rw [← subtraction]
  have p := geometric (f := fun j => f j - g j) (B := B) (r := 1)
    (fun j => by simpa using h j) n 0
  norm_num at p
  exact p

def head (x y : ℝ) (i : ℕ) := if i = 0 then x else if i = 1 then y else 0

theorem head_tail (x y : ℝ) (n : ℕ) (j : ℕ) (p : 2 ≤ j) :
    diff n (head x y) j = 0 := by
  induction n generalizing j with
  | zero => simp [diff,head,show j ≠ 0 by omega,show j ≠ 1 by omega]
  | succ n ih => rw [diff,ih _ p,ih _ (by omega),sub_zero]

theorem head_one (x y : ℝ) (n : ℕ) : diff n (head x y) 1 = y := by
  induction n with
  | zero => simp [diff,head]
  | succ n ih => rw [diff,ih,head_tail _ _ _ _ (by omega),sub_zero]

theorem head_zero (x y : ℝ) (n : ℕ) : diff n (head x y) 0 = x-n*y := by
  induction n with
  | zero => simp [diff,head]
  | succ n ih => rw [diff,ih,head_one,Nat.cast_succ]; ring

theorem first_terms (a : 0 ≤ B) (b : 0 ≤ r) (m : n*r ≤ 1)
    (h : ∀ j : ℕ, 2 ≤ j → |f j| ≤ B*r^j) :
    |diff n f 0 - (f 0 - n*f 1)| ≤ B*exp 1 := by
  let t := head (f 0) (f 1)
  have v : ∀ j, |f j - t j| ≤ B*r^j := by
    intro j
    by_cases e : 2 ≤ j
    · simpa [t,head,show j ≠ 0 by omega,show j ≠ 1 by omega] using h j e
    interval_cases j <;> simp [t,head,a,mul_nonneg a b]
  have p := geometric (f := fun j => f j - t j) v n 0
  rw [subtraction,pow_zero,mul_one] at p
  unfold t at p
  rw [head_zero] at p
  refine p.trans (mul_le_mul_of_nonneg_left ?_ a)
  have w := pow_le_pow_left₀ (by positivity : 0 ≤ 1+r)
    (show 1+r ≤ exp r by linarith only [add_one_le_exp r]) n
  rw [← exp_natCast_mul] at w
  exact w.trans (exp_le_exp.mpr m)

end
end Theory.SlabDifference
