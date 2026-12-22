import math.EuclideanWordHurwitzCount

/-!
# Checks for "the count of torus covers is `n!` times a trace"

The examples restate the main theorem of `EuclideanWordHurwitzCount`, the formula for the powers
of the sum over transpositions, the two properties of the average over conjugates, the reduction
of the trace on class functions to a trace on all functions, and the case without branch points.
The axiom reports cover the public results.
-/

open Theory.EuclideanWord.Hurwitz
open Equiv

/-- **The count is `n!` times a trace**, for all `n` and `k`. -/
example (n k : ℕ) :
    (coverCount n k : ℚ) =
      (n.factorial : ℚ) * LinearMap.trace ℚ (classSpace n) (swapOpClass n ^ k) :=
  coverCount_eq_trace n k

/-- The `k`-th power of the sum over transpositions, written out. -/
example {n : ℕ} (k : ℕ) (φ : Perm (Fin n) → ℚ) (σ : Perm (Fin n)) :
    ((swapOp n ^ k) φ) σ =
      ∑ t ∈ Fintype.piFinset fun _ : Fin k => swaps n, φ ((List.ofFn t).prod * σ) :=
  swapOp_pow_apply k φ σ

/-- The first power is the sum over single transpositions. -/
example {n : ℕ} (φ : Perm (Fin n) → ℚ) (σ : Perm (Fin n)) :
    ((swapOp n ^ 1) φ) σ = ∑ τ ∈ swaps n, φ (τ * σ) := by
  rw [pow_one, swapOp_apply]

/-- The same on class functions. -/
example {n : ℕ} (k : ℕ) (φ : classSpace n) (σ : Perm (Fin n)) :
    ((swapOpClass n ^ k) φ : Perm (Fin n) → ℚ) σ =
      ∑ t ∈ Fintype.piFinset fun _ : Fin k => swaps n,
        (φ : Perm (Fin n) → ℚ) ((List.ofFn t).prod * σ) :=
  swapOpClass_pow_apply k φ σ

/-- The average over conjugates is a class function. -/
example {n : ℕ} (φ : Perm (Fin n) → ℚ) : conjAvg n φ ∈ classSpace n :=
  conjAvg_mem φ

/-- The average over conjugates fixes the class functions. -/
example {n : ℕ} {φ : Perm (Fin n) → ℚ} (h : φ ∈ classSpace n) : conjAvg n φ = φ :=
  conjAvg_of_mem h

/-- The trace on class functions is a trace on all functions. -/
example (n k : ℕ) :
    LinearMap.trace ℚ (classSpace n) (swapOpClass n ^ k) =
      LinearMap.trace ℚ (Perm (Fin n) → ℚ) ((swapOp n ^ k) ∘ₗ conjAvg n) :=
  trace_swapOpClass_pow_eq_trace_avg n k

/-- Without branch points the count is `n!` times the dimension of the class functions. -/
example (n : ℕ) :
    (coverCount n 0 : ℚ) = (n.factorial : ℚ) * (Module.finrank ℚ (classSpace n) : ℚ) :=
  coverCount_zero_eq n

#print axioms coverCount_eq_trace
#print axioms coverCount_zero_eq
#print axioms swapOp_pow_apply
#print axioms swapOp_pow_mem
#print axioms swapOpClass_pow_coe
#print axioms swapOpClass_pow_apply
#print axioms conjAvg_mem
#print axioms conjAvg_of_mem
#print axioms trace_swapOpClass_pow_eq_trace_avg
#print axioms factorial_mul_trace_avg
#print axioms coverCount_eq_sum
