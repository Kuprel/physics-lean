import math.EuclideanWordGenusFirst

/-!
# Checks for the first higher-genus correction in SU(N)

The two defining weights coincide at N = 2. The pair contributes twice only
once N ≥ 3. At genus two the error is measured in units of N⁻², and at genus
three in units of N⁻⁴.
-/
open Theory.EuclideanWord Theory.EuclideanWord.Strings
open Filter Topology
open scoped Nat Real

example : (dualDefining 2).val = fundamental 2 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

example : (dualDefining 3).val.val = ![1,1,0] := by
  funext i
  fin_cases i <;> rfl

example : dimension (dualDefining 4).val = 4 := by
  rw [dimension_dual (by decide)]
  norm_num

example : casimirSU 4 (dualDefining 4).val.val = 15 / 4 := by
  rw [casimirSU_dual (by decide)]
  norm_num

example : LargeWeight 4 (Strings.entry ![1,1,0,0]) := Or.inr (by decide)
example : LargeWeight 4 (Strings.entry ![2,1,1,0]) := Or.inl (by decide)

example : definingTerm 3 2 = Real.exp (-(8/9)) := by
  unfold definingTerm
  norm_num

example : 0 ≤ 9 * (surfaceZSU 3 1 2 - 1) - 2 * Real.exp (-(8/9)) ∧
    9 * (surfaceZSU 3 1 2 - 1) - 2 * Real.exp (-(8/9)) ≤ 9/4 * torusZSU 3 2 := by
  have h := surfaceZSU_remainder (by decide : 3 ≤ 3) 1 (by norm_num : (0 : ℝ) < 2)
  norm_num [definingTerm] at h ⊢
  exact h

example {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => (N : ℝ)^2 * (surfaceZSU N 1 t - 1)) atTop
      (𝓝 (2 * Real.exp (-(t / 2)))) := surfaceZSU_first (h := 1) one_pos ht

example {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => (N : ℝ)^4 * (surfaceZSU N 2 t - 1)) atTop
      (𝓝 (2 * Real.exp (-(t / 2)))) := surfaceZSU_first (h := 2) (by decide) ht

example : Tendsto (fun N : ℕ => (N : ℝ)^2 * Real.log (surfaceZSU N 1 2)) atTop
    (𝓝 (2 * Real.exp (-1))) := by
  have h := surfaceZSU_log_first (h := 1) one_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

#print axioms Strings.weyl_telescopes
#print axioms Strings.weylDim_quadratic
#print axioms Strings.dimension_dual
#print axioms Strings.casimirSU_dual
#print axioms Strings.dimension_other
#print axioms Strings.surfaceZSU_remainder
#print axioms Strings.surfaceZSU_first
#print axioms Strings.surfaceZSU_log_first
