import math.MinorPairing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Polynomial identities tested against all principal minors

Quotient by the ideal whose multiples pair to zero against every
sum of principal minors. In that quotient swapping row indices
negates a product of two entries. The square of the matrix is
therefore minus its trace times itself.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open Matrix MvPolynomial Finset
open scoped InnerProductSpace

variable {N k : ℕ}

def invisible (N : ℕ) : Ideal (Ring N) where
  carrier := {p | ∀ k ≤ N, ∀ f, pair (raw N k) (p*f) = 0}
  zero_mem' := by intro _ _ _; simp [pair]
  add_mem' := by
    intro x y hx hy k h f
    change pair _ ((x+y)*f) = _
    rw [add_mul,pair,map_add,inner_add_right]
    change pair (raw N k) (x*f) + pair (raw N k) (y*f) = 0
    rw [hx k h f,hy k h f,add_zero]
  smul_mem' := by
    intro x y hy k h f
    rw [smul_eq_mul,mul_comm x y,mul_assoc]
    exact hy k h _

abbrev Test (N : ℕ) := (Ring N) ⧸ invisible N

def reduce (N : ℕ) := Ideal.Quotient.mk (invisible N)

def entry (N : ℕ) : Matrix (Fin N) (Fin N) (Test N) := (matrix N).map (reduce N)

def total (N : ℕ) := reduce N (Matrix.trace (matrix N))

theorem tested {x y : Ring N} (e : reduce N x = reduce N y) (h : k ≤ N) (f : Ring N) :
    pair (raw N k) (x*f) = pair (raw N k) (y*f) := by
  have t : x-y ∈ invisible N := Ideal.Quotient.eq.mp e
  have w : pair (raw N k) ((x-y)*f) = 0 := t k h f
  rwa [sub_mul,pair,map_sub,inner_sub_right,sub_eq_zero] at w

theorem quadratic (a b i j : Fin N) :
    (X (i,j) * X (a,b) - -(X (a,j) * X (i,b)) : Ring N) ∈ invisible N := by
  intro k h f
  rw [sub_neg_eq_add,add_mul,mul_assoc,mul_assoc]
  have t (x y : Ring N) :
      pair (raw N k) (x+y) = pair (raw N k) x + pair (raw N k) y := by
    rw [pair,pair,pair,map_add,inner_add_right]
  rw [t,swap h a b i j f,neg_add_cancel]

theorem exchange_entry (a b i j : Fin N) :
    entry N i j * entry N a b = -(entry N a j * entry N i b) := by
  change reduce N (X (i,j)) * reduce N (X (a,b)) =
    -(reduce N (X (a,j)) * reduce N (X (i,b)))
  rw [← map_mul,← map_mul,← map_neg]
  exact Ideal.Quotient.eq.mpr (quadratic a b i j)

theorem entry_trace (N : ℕ) : Matrix.trace (entry N) = total N := by
  simp [total,entry,Matrix.trace,Matrix.diag_apply]

theorem square (N : ℕ) :
    entry N * entry N = -total N • entry N := by
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,← entry_trace,Matrix.trace]
  simp only [Matrix.diag_apply,sum_mul,← sum_neg_distrib]
  exact sum_congr rfl fun a _ => (exchange_entry a j i a).trans (neg_mul (entry N a a) (entry N i j)).symm

end
end Theory.MatrixOscillator.Minor
