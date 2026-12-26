import Mathlib
import math.Irreducible

/-!
# Passing pointwise bounds to longer differences

A difference over h sites is a sum of h consecutive unit differences.
Iteration gives the square and cube estimates with no interpolation
of the sequence between lattice sites.
-/
namespace Theory.StepIntervals
noncomputable section
set_option autoImplicit false

def step (h : ℕ) (v : ℕ → ℝ) (n : ℕ) := v (n+h) - v n
def second (h : ℕ) (v : ℕ → ℝ) := step h (step h v)
def third (h : ℕ) (v : ℕ → ℝ) := step h (second h v)

theorem exchange (v : ℕ → ℝ) (h k : ℕ) :
    step h (step k v) = step k (step h v) := by
  funext n
  unfold step
  rw [Nat.add_right_comm n h k]
  ring

variable {h n : ℕ} {v : ℕ → ℝ} {a b : ℝ}

theorem extend (q : ∀ i, n ≤ i → i < n+h → a ≤ step 1 v i ∧ step 1 v i ≤ b) :
    h*a ≤ step h v n ∧ step h v n ≤ h*b := by
  induction h with
  | zero => simp [step]
  | succ k ih =>
    obtain ⟨l,u⟩ := ih fun i s t => q i s (by omega)
    obtain ⟨x,y⟩ := q (n+k) (by omega) (by omega)
    rw [show step (k+1) v n = step k v n + step 1 v (n+k) by
      simp only [step,Nat.add_assoc]
      ring,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact ⟨add_le_add l x,add_le_add u y⟩

theorem square (q : ∀ i, n ≤ i → i+2 ≤ n+2*h → a ≤ second 1 v i ∧ second 1 v i ≤ b) :
    (h:ℝ)^2*a ≤ second h v n ∧ second h v n ≤ (h:ℝ)^2*b := by
  simp only [sq,mul_assoc,second]
  refine extend fun i s t => ?_
  rw [exchange]
  exact extend fun j x y => q j (by omega) (by omega)

theorem cube (q : ∀ i, n ≤ i → i+3 ≤ n+3*h → a ≤ third 1 v i ∧ third 1 v i ≤ b) :
    (h:ℝ)^3*a ≤ third h v n ∧ third h v n ≤ (h:ℝ)^3*b := by
  rw [pow_succ',mul_assoc,mul_assoc,third]
  refine extend fun i s t => ?_
  rw [second,exchange,exchange v 1 h]
  exact square fun j x y => q j (by omega) (by omega)

theorem third_eq (h : ℕ) (v : ℕ → ℝ) (n : ℕ) :
    third h v n = v (n+3*h) - 3*v (n+2*h) + 3*v (n+h) - v n := by
  simp only [third,second,step,show n+h+h=n+2*h by omega,
    show n+2*h+h=n+3*h by omega]
  ring

theorem third_bound {B : ℝ} (q : ∀ i, n ≤ i → i ≤ n+3*h → |v i| ≤ B) :
    |third h v n| ≤ 8*B := by
  have x := abs_le.mp (q n le_rfl (by omega))
  have y := abs_le.mp (q (n+h) (by omega) (by omega))
  have z := abs_le.mp (q (n+2*h) (by omega) (by omega))
  have w := abs_le.mp (q (n+3*h) (by omega) le_rfl)
  rw [third_eq]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end Theory.StepIntervals
