import math.MinorSeries
import math.MinorTrace

/-!
# Reducing every centered minor under contraction

In the quotient by polynomials invisible to the principal minors
their generating polynomial has geometric coefficients. The shift
by the average trace leaves an explicit finite binomial sum.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset

variable {N k : ℕ}

def fraction (N k : ℕ) : ℝ :=
  ∑ r ∈ range (k+1), ((N-k+r).choose r : ℝ) * (-(N:ℝ)⁻¹)^r

theorem reduce_raw (N k : ℕ) : reduce N (raw N k) = total N ^ k := by
  have e : reduce N (raw N k) = minor (entry N) k := by
    rw [raw,minor,minor,map_sum]
    apply sum_congr rfl
    intro s _
    rw [RingHom.map_det]
    rfl
  rw [e,minor_trace _ _ (square N) (entry_trace N)]

theorem centered_expansion (h : k ≤ N) :
    column N k = ∑ r ∈ range (k+1), (↑((N-k+r).choose r) : Ring N) *
      raw N (k-r) * (C (shiftUnit N) * trace N)^r := by
  rw [column,center,shifted_raw _ _ h,mean,shiftUnit,map_neg,neg_mul]
  rfl

theorem reduce_column (h : k ≤ N) :
    reduce N (column N k) = reduce N (C (fraction N k : ℂ) * trace N ^ k) := by
  rw [centered_expansion h,fraction,Complex.ofReal_sum,map_sum,map_sum,
    sum_mul,map_sum]
  apply sum_congr rfl
  intro r hr
  have d := mem_range_succ_iff.mp hr
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_natCast,← shiftUnit]
  simp only [map_mul,map_pow,map_natCast,reduce_raw]
  change ↑((N-k+r).choose r) * total N^(k-r) * (reduce N (C (shiftUnit N)) * total N)^r =
    ↑((N-k+r).choose r) * reduce N (C (shiftUnit N))^r * total N^k
  rw [mul_pow,show total N ^ k = total N^(k-r) * total N^r by
    rw [← pow_add,Nat.sub_add_cancel d]]
  ring

end
end Theory.MatrixOscillator.Minor
