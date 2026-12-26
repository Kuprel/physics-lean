import math.DropletCellFilling
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Exact harmonic brackets in the quantized phase plane

Use one holomorphic oscillator in cell units. The q-th creation
operator multiplies by X^q, and annihilation differentiates q times.
In a lowest-weight quantization the norm squared of the collective
excitation is the occupied trace of this commutator. At degree zero
the observable is the fixed total flux instead.
-/
namespace Theory.Droplet.Cell
noncomputable section
set_option autoImplicit false
open Polynomial Finset

def commutator (q : ℕ) (p : ℂ[X]) :=
  derivative^[q] (X^q * p) - X^q * derivative^[q] p

def diagonal (q j : ℕ) : ℝ := ((commutator q (X^j)).coeff j).re

def total (w : ℕ → ℝ) (q : ℕ) :=
  if q = 0 then (∑' j, w j)^2 else moment w (diagonal q)

variable {N j q : ℕ} {w : ℕ → ℝ}

theorem upward (q j : ℕ) :
    derivative^[q] (X^q * X^j : ℂ[X]) = C ((j+1).ascFactorial q:ℂ) * X^j := by
  rw [← pow_add,Nat.add_comm q,iterate_derivative_X_pow_eq_C_mul,
    Nat.add_descFactorial_eq_ascFactorial,Nat.add_sub_cancel]

theorem downward (q j : ℕ) :
    X^q * derivative^[q] (X^j : ℂ[X]) = C (j.descFactorial q:ℂ) * X^j := by
  rw [iterate_derivative_X_pow_eq_C_mul]
  rcases lt_or_ge j q with h|h
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
  rw [mul_left_comm,← pow_add,Nat.add_sub_of_le h]

theorem diagonal_eq (q j : ℕ) :
    diagonal q j = ((j+1).ascFactorial q:ℝ) - j.descFactorial q := by
  rw [diagonal,commutator,upward,downward,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  simp

theorem lower_sum (N q : ℕ) :
    ∑ j ∈ range N, (j.descFactorial q:ℝ) =
    ∑ j ∈ range (N-q), ((j+1).ascFactorial q:ℝ) := by
  rcases lt_or_ge N q with h|h
  · rw [Nat.sub_eq_zero_of_le h.le,range_zero,sum_empty]
    exact sum_eq_zero fun j hj => by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr ((mem_range.mp hj).trans h),Nat.cast_zero]
  rw [← sum_range_add_sum_Ico _ h,sum_Ico_eq_sum_range]
  have t : ∑ j ∈ range q, (j.descFactorial q:ℝ) = 0 := by
    exact sum_eq_zero fun j hj => by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hj),Nat.cast_zero]
  rw [t,zero_add]
  exact sum_congr rfl fun j _ => by rw [Nat.add_comm q,Nat.add_descFactorial_eq_ascFactorial]

theorem Disk.occupied_trace (h : Disk N w) (hq : 0 < q) :
    total w q = ∑ j ∈ Ico (N-q) N, ((j+1).ascFactorial q:ℝ) := by
  rw [total,ite_eq_right hq.ne',h.moment_eq]
  simp_rw [diagonal_eq]
  rw [sum_sub_distrib,lower_sum,← sum_range_add_sum_Ico
    (fun j => ((j+1).ascFactorial q:ℝ)) (Nat.sub_le N q),add_sub_cancel_left]

theorem Disk.count (h : Disk N w) : total w 0 = (N:ℝ)^2 := by
  rw [total,ite_eq_left rfl,h.flux.tsum_eq]

theorem Disk.positive (h : Disk N w) (hn : 0 < N) (q : ℕ) : 0 < total w q := by
  rcases q.eq_zero_or_pos with e|d
  · rw [e,h.count]; positivity
  rw [h.occupied_trace d]
  exact sum_pos (fun _ _ => by positivity)
    ⟨N-q,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩

end
end Theory.Droplet.Cell
