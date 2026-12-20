import math.MinorGradient

/-!
# Direct contractions of matrix entries with minors

Use the factorial occupation inner product on the matrix entries.
A pair of variables inside the test can exchange their row indices
at the cost of one minus sign. A trace factor on the test lowers
the degree of the target minor by one.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open MvPolynomial Matrix Finset CompletedFock
open scoped InnerProductSpace

variable {N k : ℕ}

def trace (N : ℕ) : Ring N := Matrix.trace (matrix N)
def pair (f g : Ring N) := ⟪embed f,embed g⟫_ℂ

theorem grad_injective {f g : Ring N} (d : 0 < k) (e : (k:Ring N)*f = (k:Ring N)*g) :
    f = g := mul_left_cancel₀ (by exact_mod_cast d.ne') e

theorem raw_exchange (h : k ≤ N) (a b i j : Fin N) :
    pderiv (a,b) (pderiv (i,j) (raw N k)) =
      -pderiv (i,b) (pderiv (a,j) (raw N k)) := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [raw,maximal]
    exact exchange a b i j
  | of_succ k h ih =>
    have u (x : Entry N) (f : Ring N) :
        pderiv x (((N-k:ℕ):Ring N) * f) = ((N-k:ℕ):Ring N) * pderiv x f := by
      rw [pderiv_mul,show pderiv x (↑(N-k:ℕ):Ring N) = 0 from by
        rw [← map_natCast (C : ℂ →+* Ring N),pderiv_C],zero_mul,zero_add]
    have t := congrArg gradient ih
    have y (f : Ring N) : gradient (-f) = -gradient f := by simp [gradient,sum_neg_distrib]
    rw [y,grad_partial,grad_partial,grad_partial,grad_partial,grad_raw h,u,u,u,u,
      ← mul_neg] at t
    exact grad_injective (by omega : 0 < N-k) t

theorem pair_X (i : Entry N) (f g : Ring N) :
    pair f (X i * g) = pair (pderiv i f) g := by
  rw [pair,pair,← inner_conj_symm,← inner_conj_symm (embed (pderiv i f))]
  exact congrArg _ (ladder_adjoint i g f)

theorem pair_smul (f g : Ring N) (c : ℂ) :
    pair f (C c * g) = c * pair f g := by
  rw [pair,pair,← MvPolynomial.smul_eq_C_mul,map_smul,inner_smul_right]

theorem pair_trace (f g : Ring N) :
    pair f (trace N * g) = pair (gradient f) g := by
  simp only [trace,Matrix.trace,diag_apply,matrix,of_apply,sum_mul,gradient,pair,map_sum,
    inner_sum,sum_inner]
  exact sum_congr rfl fun i _ => pair_X (i,i) f g

theorem contract (h : k+1 ≤ N) (f : Ring N) :
    pair (raw N (k+1)) (trace N * f) = (N-k:ℕ) * pair (raw N k) f := by
  rw [pair_trace,grad_raw h,← map_natCast (C : ℂ →+* Ring N),← MvPolynomial.smul_eq_C_mul,
    pair,pair,map_smul,inner_smul_left,map_natCast]

theorem swap (h : k ≤ N) (a b i j : Fin N) (f : Ring N) :
    pair (raw N k) (X (i,j) * (X (a,b) * f)) =
      -pair (raw N k) (X (a,j) * (X (i,b) * f)) := by
  rw [pair_X,pair_X,pair_X,pair_X,raw_exchange h,pair,pair,map_neg,inner_neg_left]

end
end Theory.MatrixOscillator.Minor
