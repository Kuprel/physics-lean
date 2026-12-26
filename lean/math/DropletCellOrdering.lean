import math.DropletCellBracket
import math.DropletCellSeries
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The two orderings of a harmonic moment

Putting derivatives after creation convolves the reverse ordering
with the Gaussian of variance one. This follows from Vandermonde's
binomial identity, with no many-body state-space assumption.
-/
namespace Theory.Droplet.Cell
noncomputable section
set_option autoImplicit false
open Finset

def lowerTrace (N q : ℕ) := ∑ j ∈ range N, (j.descFactorial q:ℝ)

def upperTrace (N q : ℕ) := ∑ j ∈ range N, ((j+1).ascFactorial q:ℝ)

def constantTrace (N q : ℕ) : ℝ := if q = 0 then (N:ℝ)^2 else 0

def centered (N : ℕ) := shift (-(N:ℝ)⁻¹) (total (filled N))

theorem row (j q : ℕ) :
    shift 1 (fun k => (j.descFactorial k:ℝ)) q = ((j+1).ascFactorial q:ℝ) := by
  rw [shift_choose,← Nat.add_descFactorial_eq_ascFactorial,Nat.add_comm j,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_mul,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,Nat.cast_mul,
    ← Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hr)]
  push_cast
  ring

theorem orderings (N : ℕ) : upperTrace N = shift 1 (lowerTrace N) := by
  funext q
  rw [upperTrace,shift]
  simp only [lowerTrace,Finset.mul_sum]
  rw [sum_comm (s := range (q+1))]
  exact sum_congr rfl fun j _ => (row j q).symm

theorem uncentered (N : ℕ) :
    total (filled N) = shift 1 (lowerTrace N) - lowerTrace N + constantTrace N := by
  rw [← orderings]
  funext q
  rw [Pi.add_apply,Pi.sub_apply]
  rcases q.eq_zero_or_pos with h|h
  · rw [h,(filling N).count]
    simp [constantTrace,upperTrace,lowerTrace]
  rw [total,ite_eq_right h.ne',(filling N).moment_eq,constantTrace,ite_eq_right h.ne',add_zero,
    upperTrace,lowerTrace,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => diagonal_eq _ _

theorem shift_add (t : ℝ) (u v : ℕ → ℝ) : shift t (u+v) = shift t u + shift t v := by
  funext q
  simp only [shift,Pi.add_apply,mul_add,sum_add_distrib]

theorem shift_sub (t : ℝ) (u v : ℕ → ℝ) : shift t (u-v) = shift t u - shift t v := by
  funext q
  simp only [shift,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem shift_constant (t : ℝ) (N q : ℕ) :
    shift t (constantTrace N) q = (q.factorial:ℝ) * t^q * N^2 := by
  rw [shift_choose,sum_eq_single_of_mem q (mem_range_succ_iff.mpr le_rfl)]
  · simp [constantTrace]
  intro j hj ne
  have d : q-j ≠ 0 := by rw [mem_range_succ_iff] at hj; omega
  simp [constantTrace,d]

theorem center_formula (N q : ℕ) :
    centered N q = shift (1-(N:ℝ)⁻¹) (lowerTrace N) q -
      shift (-(N:ℝ)⁻¹) (lowerTrace N) q + (q.factorial:ℝ)*(-(N:ℝ)⁻¹)^q*N^2 := by
  rw [centered,uncentered,shift_add,shift_sub,compose,Pi.add_apply,Pi.sub_apply,
    shift_constant,add_comm (-(N:ℝ)⁻¹),← sub_eq_add_neg 1]

end
end Theory.Droplet.Cell
