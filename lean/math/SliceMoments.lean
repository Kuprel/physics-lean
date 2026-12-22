import math.SliceEquation

/-!
# Uniform moment bounds for spatial profiles

A row may be chosen independently on each torus. Its location plays
no part in the bound. The sign of the spatial test is unrestricted.
-/
namespace Theory.SliceMoments
open QuarticLattice Finset SliceEnergy
open MassiveGreen (spacing_pos)
open BulkDistribution (weight wp coord)

open PolynomialComparison (form X)
open SmearFourth (E)
open PowerClustering (gauss)
open Filter
noncomputable section
variable {n : ℕ} {t M : ℝ} {g : Axis n → ℝ}

def Bound (M : ℝ) (g : Axis n → ℝ) : Prop :=
  ∀ j, |g j| ≤ weight (coord j) * M

theorem Bound.nn (h : Bound M g) : 0 ≤ M :=
  nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h 0)) (wp _)

theorem Bound.mass (h : Bound M g) : spacing n * ∑ j, |g j| ≤ 4 * M := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => h j) (spacing_pos n).le).trans ?_
  rw [← sum_mul, ← mul_assoc, mul_sum]
  exact mul_le_mul_of_nonneg_right (BulkDistribution.total n) h.nn

theorem Bound.size (h : Bound M g) : SliceEnergy.size g ≤ 4 * M ^ 2 := by
  have b (j : Axis n) : g j ^ 2 ≤ |g j| * M := by
    have w : weight (coord j) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left ((h j).trans (mul_le_of_le_one_left h.nn w)) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => b j) (spacing_pos n).le).trans ?_
  rw [← sum_mul, ← mul_assoc, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.mass h.nn

theorem Bound.dual (h : Bound M g) (i : Axis n) : Dual (coeff i g) (16 * M ^ 2) := by
  intro v
  exact (SliceEnergy.dual i g v).trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.size] : 4 * SliceEnergy.size g ≤ 16 * M ^ 2) (energy_nonneg _))

theorem Bound.dual_sub (h : Bound M g) (i j : Axis n) :
    Dual (coeff i g - coeff j g) (|coord i - coord j| * (4 * M ^ 2)) := by
  intro v
  exact (SliceEnergy.dual_sub i j g v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.size (abs_nonneg _)) (energy_nonneg _))

abbrev Times := ∀ n, Axis n
abbrev Samples := ∀ n, Axis n → ℝ

def plus (g : Samples) : Samples := fun n j => max (g n j) 0
def All (M : ℝ) (g : Samples) := ∀ n, Bound M (g n)

variable {g : Samples}

theorem All.plus (h : All M g) : All M (SliceMoments.plus g) := by
  intro n j
  rw [SliceMoments.plus, abs_of_nonneg (le_max_right _ _)]
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans (h n j)

theorem All.neg (h : All M g) : All M (-g) := by
  intro n j
  simpa only [Pi.neg_apply, abs_neg] using h n j

end
end Theory.SliceMoments
