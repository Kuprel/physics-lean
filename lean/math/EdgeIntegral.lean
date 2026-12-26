import math.FermiEdge
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Integrated error at the edge

The missing occupation inside the unit disk, in units of π, is
exactly exp(-n) nⁿ/n!. Stirling's formula controls both its magnitude
and its leading constant.
-/
namespace Theory.FermiEdge
noncomputable section
set_option autoImplicit false
open Real Filter Topology

def level (n : ℕ) (x : ℝ) := x^n / n.factorial

theorem level_succ (n : ℕ) (x : ℝ) :
    (↑(n+1 : ℕ) : ℝ) * level (n+1) x = x * level n x := by
  rw [level, level, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have h : (↑(n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem level_deriv (n : ℕ) (x : ℝ) : HasDerivAt (level (n+1)) (level n x) x := by
  apply (((hasDerivAt_id' x).pow (n+1)).div_const ((n+1).factorial : ℝ)).congr_deriv
  rw [level, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have h : (↑(n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem partial_succ (n : ℕ) (x : ℝ) : partialExp (n+1) x = partialExp n x + level n x :=
  Finset.sum_range_succ _ _

theorem partial_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (partialExp (n+1)) (partialExp n x) x := by
  induction n with
  | zero =>
    rw [show partialExp (0+1) = fun _ => 1 by funext t; simp [partialExp]]
    simpa [partialExp] using hasDerivAt_const x (1:ℝ)
  | succ n ih =>
    rw [show partialExp (n+1+1) = partialExp (n+1) + level (n+1) by
      funext y; exact partial_succ _ _, partial_succ n x]
    exact ih.add (level_deriv n x)

def cutoff (n : ℕ) (x : ℝ) := partialExp n x * exp (-x)

theorem cutoff_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (cutoff (n+1)) (-(level n x * exp (-x))) x := by
  apply ((partial_deriv n x).mul (hasDerivAt_id' x).neg.exp).congr_deriv
  rw [partial_succ, Pi.neg_apply]
  ring

theorem cutoff_zero (n : ℕ) : cutoff (n+1) 0 = 1 := by
  induction n with
  | zero => simp [cutoff, partialExp]
  | succ n ih =>
    rw [cutoff, partial_succ, show level (n+1) 0 = 0 by simp [level], add_zero]
    exact ih

def primitive (n : ℕ) (t : ℝ) := t * cutoff n (n*t) - cutoff (n+1) (n*t)

theorem primitive_deriv {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    HasDerivAt (primitive n) (occupation n t) t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let d := ((hasDerivAt_id' t).const_mul (↑(m+1 : ℕ) : ℝ))
  have h (j : ℕ) := (cutoff_deriv j ((↑(m+1 : ℕ) : ℝ)*t)).comp
    (h := fun x : ℝ => (↑(m+1 : ℕ) : ℝ)*x) t d
  apply (((hasDerivAt_id' t).mul (h m)).sub (h (m+1))).congr_deriv
  simp only [Function.comp_apply, mul_one, one_mul]
  change _ = cutoff (m+1) _
  linear_combination exp (-((↑(m+1 : ℕ) : ℝ)*t)) * level_succ m ((↑(m+1 : ℕ) : ℝ)*t)

theorem occupation_cont (n : ℕ) : Continuous (occupation n) := by
  unfold occupation partialExp
  fun_prop

def deficit (n : ℕ) := level n n * exp (-(n:ℝ))

theorem endpoints (n : ℕ) :
    primitive n 1 - primitive n 0 = 1 - deficit n := by
  simp only [primitive, mul_one, one_mul, mul_zero, zero_mul, cutoff_zero]
  rw [deficit, cutoff, cutoff, partial_succ]
  ring

theorem deficit_eq (n : ℕ) :
    deficit n = ((n:ℝ) / exp 1)^n / n.factorial := by
  rw [deficit, level, div_pow, ← Real.exp_natCast_mul, mul_one, Real.exp_neg]
  ring

theorem deficit_bound {n : ℕ} (hn : n ≠ 0) :
    deficit n ≤ 1 / √(2 * π * n) := by
  rw [deficit_eq, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact Stirling.le_factorial_stirling _

theorem deficit_limit :
    Tendsto (fun n : ℕ => √(2 * n : ℝ) * deficit n) atTop (𝓝 (1 / √π)) := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi.inv₀ (by positivity)
  rw [one_div]
  convert h using 1
  funext n
  rw [deficit_eq, Stirling.stirlingSeq, inv_div, mul_div_assoc]

end
end Theory.FermiEdge
