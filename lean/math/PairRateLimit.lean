import math.PairLabels

/-!
# The relative error of the elementary oscillator

Normalize the linear creation amplitude to its vacuum value. On
any sequence of number states the relative error vanishes exactly
when the charge divided by the adjoint dimension vanishes.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open TraceBasis OccupationShift Filter Topology
variable {n : ℕ} (h : 2 ≤ n)

def linearRate (a : Counts n) : ℝ :=
  Real.sqrt (2 * (a (pair h) + 1 : ℝ) * (adjointDim n:ℝ))

def linear : Shift (Counts n) := { weights h with rate := linearRate h }

def density (n p : ℕ) := (p:ℝ) / adjointDim n

def relative (a : Counts n) := rate h a / linearRate h a - 1

theorem paired_charge (a : Counts n) : 2 * a (pair h) ≤ charge a := by
  by_cases e : pair h ∈ a.support
  · rw [charge,Finsupp.weight_apply,Finsupp.sum]
    have k := Finset.single_le_sum (f := fun i => a i • size i) (fun i _ => Nat.zero_le _) e
    simpa only [smul_eq_mul,size,pair,Nat.zero_add,mul_comm] using k
  rw [Finsupp.notMem_support_iff.mp e,mul_zero]
  exact Nat.zero_le _

theorem positive_dim (hn : 2 ≤ n) : 0 < (adjointDim n:ℝ) := by
  exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (dim_min hn))

theorem linear_pos (a : Counts n) : 0 < linearRate h a := by
  have d := positive_dim h
  unfold linearRate
  positivity

theorem relative_formula (a : Counts n) :
    (1 + relative h a)^2 = 1 + 2*((charge a:ℝ) - a (pair h)) / adjointDim n := by
  have d := positive_dim h
  rw [relative,add_sub_cancel,div_pow,rate,Real.sq_sqrt (step_pos h a).le,
    linearRate,Real.sq_sqrt (by positivity),step]
  field_simp
  ring

theorem relative_nonneg (a : Counts n) : 0 ≤ relative h a := by
  have e : (a (pair h):ℝ) ≤ charge a :=
    Nat.cast_le.mpr (Finsupp.le_weight size (by unfold size; omega) a)
  have x := relative_formula h a
  have q : 0 ≤ 2*((charge a:ℝ) - a (pair h)) / adjointDim n := by
    have := sub_nonneg.mpr e
    positivity
  have u : 0 < 1 + relative h a := by
    rw [relative,add_sub_cancel]
    exact div_pos (rate_pos h a) (linear_pos h a)
  nlinarith

theorem bounds (a : Counts n) :
    relative h a ≤ density n (charge a) ∧
    density n (charge a) ≤ relative h a * (2 + relative h a) := by
  have low : 2 * (a (pair h):ℝ) ≤ charge a := by exact_mod_cast paired_charge h a
  have d := positive_dim h
  have b := relative_formula h a
  rw [density]
  have l : (charge a:ℝ) / adjointDim n ≤
      2*((charge a:ℝ) - a (pair h)) / adjointDim n :=
    (div_le_div_iff_of_pos_right d).mpr (by linarith)
  have u : 2*((charge a:ℝ) - a (pair h)) / adjointDim n ≤
      2 * ((charge a:ℝ) / adjointDim n) := by
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right d).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) (a (pair h)))])
  constructor <;> nlinarith [sq_nonneg (relative h a)]

theorem dilute_iff {ι : Type*} {l : Filter ι} (N : ι → ℕ) (hn : ∀ i, 2 ≤ N i)
    (a : ∀ i, Counts (N i)) :
    Tendsto (fun i => relative (hn i) (a i)) l (𝓝 0) ↔
      Tendsto (fun i => density (N i) (charge (a i))) l (𝓝 0) := by
  constructor
  · intro e
    refine squeeze_zero (fun _ => by unfold density; positivity)
      (fun i => (bounds (hn i) (a i)).2) ?_
    simpa only [zero_mul] using e.mul (tendsto_const_nhds (x := (2:ℝ)) |>.add e)
  · exact fun e => squeeze_zero (fun i => relative_nonneg (hn i) (a i))
      (fun i => (bounds (hn i) (a i)).1) e

end
end Theory.MatrixOscillator.PairMode
