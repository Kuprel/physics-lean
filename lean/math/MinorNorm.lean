import math.MinorContraction
import math.MinorDiagonal

/-!
# Matrix norm and signed charge transition

The matrix oscillator alone determines the trace-subtracted norm
and the full signed three-state numerator. The light trace norm
is kept separate to expose its role in setting the unit.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open MvPolynomial CompletedFock
open scoped InnerProductSpace

variable {N k q : ℕ}

def mass (N k : ℕ) := fraction N k * N.descFactorial k

theorem column_pair (n : 0 < N) (h : k ≤ N) :
    pair (column N k) (column N k) = (mass N k : ℂ) := by
  rw [column,project_left n,← column]
  have e := tested (reduce_column h) h 1
  rw [mul_one,mul_one,pair_smul,diagonal h] at e
  rw [e,mass,Complex.ofReal_mul,Complex.ofReal_natCast]

theorem column_norm (n : 0 < N) (h : k ≤ N) :
    ‖embed (column N k)‖^2 = mass N k := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K _).symm.trans (column_pair n h)

theorem transition (n : 0 < N) (h : k ≤ N) (d : q ≤ k) :
    pair (column N k) (probe N q * column N (k-q)) =
      sign N q * ((N-k+1).ascFactorial q:ℂ) * mass N (k-q) := by
  rw [← column_pair n (by omega : k-q ≤ N)]
  exact emission h d _

theorem phase_real (N q : ℕ) : starRingEnd ℂ (sign N q) = sign N q := by
  simp [sign,shiftUnit]

theorem three_point (n : 0 < N) (h : k ≤ N) (d : q ≤ k) :
    ⟪embed (probe N q * column N (k-q)),embed (column N k)⟫_ℂ =
      sign N q * ((N-k+1).ascFactorial q:ℂ) * mass N (k-q) := by
  simpa only [pair,inner_conj_symm,map_mul,phase_real,map_natCast,Complex.conj_ofReal]
    using congrArg (starRingEnd ℂ) (transition n h d)

end
end Theory.MatrixOscillator.Minor
