import math.StepIntervals

/-!
# The supporting line at a pair of neighboring lattice sites

Under discrete convexity that line lies below all data. If the
function is bounded on a window with the pair near the middle,
subtracting the line leaves a bounded nonnegative function there.
-/
namespace Theory.StepIntervals
noncomputable section
set_option autoImplicit false

def Rising (L : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ j, j+2 ≤ L → 2*f (j+1) ≤ f j + f (j+2)

def tangent (f : ℕ → ℝ) (k j : ℕ) := f k + (j - (k:ℝ)) * step 1 f k

variable {L n h : ℕ} {f : ℕ → ℝ} {B : ℝ}

theorem Rising.increasing (d : Rising L f) {m : ℕ} (a : m ≤ n) (b : n+1 ≤ L) :
    step 1 f m ≤ step 1 f n := by
  induction n, a using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    apply (ih (by omega)).trans
    have t := d i (by omega)
    unfold step
    linarith only [t]

theorem Rising.support (d : Rising L f) (p : n+1 ≤ L) (j : ℕ) (b : j ≤ L) :
    tangent f n j ≤ f j := by
  unfold tangent
  rcases le_total n j with s|s
  · have u := (extend (v := f) (n := n) (h := j-n)
      (a := step 1 f n) (b := step 1 f (j-1))
      (fun _ x y => ⟨d.increasing x (by omega),d.increasing (by omega) (by omega)⟩)).1
    change _ ≤ f (n+(j-n)) - f n at u
    rw [Nat.add_sub_of_le s,Nat.cast_sub s] at u
    linarith only [u]
  have u := (extend (v := f) (n := j) (h := n-j)
    (a := step 1 f j) (b := step 1 f n)
    (fun _ x y => ⟨d.increasing x (by omega),d.increasing (by omega) p⟩)).2
  change f (j+(n-j)) - f j ≤ _ at u
  rw [Nat.add_sub_of_le s,Nat.cast_sub s] at u
  linarith only [u]

theorem Rising.local_bound (d : Rising L f) (p : 1 ≤ h) (x : h ≤ n) (y : n+h ≤ L)
    (q : ∀ i, n ≤ i+h → i ≤ n+h → |f i| ≤ B)
    (j : ℕ) (a : n ≤ j+h) (b : j ≤ n+h) :
    0 ≤ f j - tangent f n j ∧ f j - tangent f n j ≤ 4*B := by
  have u := abs_le.mp (q n (by omega) (by omega))
  have v := abs_le.mp (q j a b)
  have e := (abs_le.mp (q (n+h) (by omega) le_rfl)).2
  have g := (abs_le.mp (q (n-h) (by omega) (by omega))).2
  have r := (d.support (n := n) (by omega) (n+h) y).trans e
  have l := (d.support (n := n) (by omega) (n-h) (by omega)).trans g
  refine ⟨sub_nonneg.mpr (d.support (by omega) j (b.trans y)),?_⟩
  unfold tangent at r l ⊢
  rw [Nat.cast_add] at r
  rw [Nat.cast_sub x] at l
  have w : (n:ℝ) ≤ j+(h:ℝ) := by exact_mod_cast a
  have z : (j:ℝ) ≤ n+(h:ℝ) := by exact_mod_cast b
  rcases le_total 0 (step 1 f n) with k|k
  · linarith only [v.2,u.1,r,mul_le_mul_of_nonneg_right w k]
  linarith only [v.2,u.1,l,mul_le_mul_of_nonpos_right z k]

end
end Theory.StepIntervals
