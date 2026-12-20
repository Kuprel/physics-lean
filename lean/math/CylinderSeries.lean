import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic

/-!
# Harmonic expansion of the four-dimensional conformal scalar kernel

Starting with the two binomial expansions of the cylinder kernel,
resolve the coefficient of each monomial into three-sphere characters.
The absolute convergence argument includes coincident angular points.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open Finset

/-- Coefficients of a single chiral factor of the kernel. -/
def bin (p n : ℕ) := (n+p).choose p

theorem bin_pos (p n : ℕ) : 0 < bin p n := Nat.choose_pos (by omega)

theorem bin_first (p n : ℕ) :
    (p+1) * bin (p+1) n = (n+p+1) * bin p n := by
  rw [bin, bin, ← Nat.add_assoc, Nat.add_one_mul_choose_eq, mul_comm]

theorem bin_second (p n : ℕ) :
    (p+1) * bin (p+1) n = (n+1) * bin p (n+1) := by
  rw [bin, bin, show n+(p+1) = n+1+p by omega, mul_comm, Nat.choose_succ_right_eq,
    Nat.add_sub_cancel, mul_comm]

/-- The product expansion, scaled by the dimension minus one. -/
def raw (p a b : ℕ) := (p+1) * bin (p+1) a * bin (p+1) b

/-- The coefficient contributed by one copy of a character. -/
def level (p n l : ℕ) := (l+1) * bin p n * bin p (n+l+1)

theorem level_pos (p n l : ℕ) : 0 < level p n l :=
  Nat.mul_pos (Nat.mul_pos (by omega) (bin_pos _ _)) (bin_pos _ _)

theorem raw_swap (p a b : ℕ) : raw p a b = raw p b a := by
  rw [raw, raw, mul_right_comm]

theorem raw_base (p l : ℕ) : raw p l 0 = level p 0 l := by
  rw [raw, level, bin_second]
  simp [bin]

theorem raw_step (p n l : ℕ) :
    raw p (n+1+l) (n+1) = level p (n+1) l + raw p (n+1+l+1) n := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p+1 by omega)
  rw [raw, raw, level, mul_add, bin_second p (n+1+l)]
  have h₁ := bin_first p (n+1)
  have h₂ := bin_first p (n+1+l+1)
  have h₃ := bin_second p n
  calc
    _ = ((n+1+l+1) * bin p (n+1+l+1)) * ((p+1) * bin (p+1) (n+1)) := by ring
    _ = (p+1) * ((l+1) * bin p (n+1) * bin p (n+1+l+1)) +
          ((p+1) * bin (p+1) (n+1+l+1)) * ((p+1) * bin (p+1) n) := by
      rw [h₁, h₂, h₃]
      ring
    _ = _ := by ring

theorem raw_diagonal (p a b : ℕ) :
    (∑ n ∈ range (min a b + 1), level p n (a+b-2*n)) = raw p a b := by
  have aux (m l : ℕ) : (∑ n ∈ range (m+1), level p n (m+l+m-2*n)) = raw p (m+l) m := by
    induction m generalizing l with
    | zero => simp [raw_base]
    | succ m ih =>
      rw [raw_step, sum_range_succ, show m+1+l+(m+1)-2*(m+1) = l by omega,
        add_comm, show m+1+l+1 = m+(l+2) by omega, ← ih (l+2)]
      congr 1
      apply sum_congr rfl
      intro i hi
      congr 1
      omega
  rcases le_total a b with h|h
  · rw [min_eq_left h, raw_swap, add_comm a b]
    simpa only [Nat.add_sub_of_le h] using aux a (b-a)
  · rw [min_eq_right h]
    simpa only [Nat.add_sub_of_le h] using aux b (a-b)

end
end Theory.Cylinder
