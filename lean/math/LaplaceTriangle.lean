import Mathlib
import math.Irreducible

/-!
# The triangular weights of a spatial average

Each positive lag below n occurs twice for each starting point
with room for that lag. The diagonal supplies a nonnegative remainder
in the left Riemann sum.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open Finset

def row (f : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, f (Nat.dist i j)

theorem last (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), f (Nat.dist n i)) = ∑ i ∈ range (n+1), f i := by
  rw [← sum_range_reflect f]
  refine sum_congr rfl fun i hi => congrArg f ?_
  simp only [Finset.mem_range] at hi
  unfold Nat.dist
  omega

theorem row_step (f : ℕ → ℝ) (n : ℕ) :
    row f (n+1) = row f n + 2 * (∑ i ∈ range (n+1), f i) - f 0 := by
  have h : (∑ i ∈ range n, f (Nat.dist i n)) + f 0 = ∑ i ∈ range (n+1), f i := by
    rw [← last,sum_range_succ (fun i => f (Nat.dist n i))]
    simp only [Nat.dist_self]
    refine congrArg (· + f 0) (sum_congr rfl fun i _ => congrArg f (Nat.dist_comm _ _))
  rw [row,sum_range_succ,last]
  simp_rw [sum_range_succ (f := fun j => f (Nat.dist _ j)) (n := n)]
  rw [sum_add_distrib,row]
  linarith only [h]

def triangle (f : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, ((n:ℝ)-i)*f i

theorem triangle_step (f : ℕ → ℝ) (n : ℕ) :
    triangle f (n+1) = triangle f n + ∑ i ∈ range (n+1), f i := by
  rw [triangle,triangle,sum_range_succ,sum_range_succ f,← add_assoc,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    push_cast
    ring
  push_cast
  ring

theorem count (f : ℕ → ℝ) (n : ℕ) :
    2 * triangle f n = row f n + n*f 0 := by
  induction n with
  | zero => simp [triangle,row]
  | succ n ih =>
    rw [triangle_step,row_step,Nat.cast_succ]
    linarith only [ih]

theorem triangle_pos {f : ℕ → ℝ} {n : ℕ} (p : 0 ≤ row f n) (q : 0 ≤ f 0) :
    0 ≤ triangle f n := by
  have e := count f n
  linarith only [e,p,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) q]

end
end Theory.LaplaceTests
