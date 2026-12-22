import math.GreenContinuity
import physics.BulkTransport
import physics.RegionLimit

namespace Theory.GreenContinuity
open BulkDistribution (Plane point coord)
open BulkTransport (index)
open GreenWaves (dx dy)
open Finset Real QuarticLattice MassiveGreen
noncomputable section
variable {n : ℕ} {m M : ℝ}

open UniformGreen

def bound₃ := √(4 * GreenPowers.level 2 ^ 5)

theorem cubic (p : 1 ≤ m) {w : Site n → ℝ} (u : ∀ i, w i ≤ spacing n^2) (i j : Site n) :
    ∑ x, w x * (green m i x ^ 3 * |green m i x - green m j x|) ≤
      bound₃ * (spacing n * dist (wave m i) (wave m j)) := by
  have hp := zero_lt_one.trans_le p
  have a := spacing_pos n
  have b : spacing n^2 * (∑ x, (green m i x ^ 3)^2) ≤ 4 * GreenPowers.level 2 ^ 5 := by
    have h : spacing n^2 ≤ (m*spacing n)^2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ p)
    exact (mul_le_mul_of_nonneg_right h (sum_nonneg (fun _ _ => sq_nonneg _))).trans
      (bound hp (fits p n) i 2)
  have d : ∑ x, |green m i x - green m j x|^2 = dist (wave m i) (wave m j)^2 := by
    rw [PiLp.dist_sq_eq_of_L2]
    simp only [Real.dist_eq]
    rfl
  have r := sqrt_le_sqrt b
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq a.le] at r
  calc
    _ ≤ ∑ x, spacing n^2 * (green m i x ^ 3 * |green m i x - green m j x|) := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_right (u x)
        (mul_nonneg (pow_nonneg (nonneg hp _ _) _) (abs_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum]
      have c := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => green m i x ^ 3)
        (fun x => |green m i x - green m j x|)
      rw [d,Real.sqrt_sq dist_nonneg] at c
      refine (mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right r (mul_nonneg a.le dist_nonneg))
      ring

theorem local_cubic {ε : ℝ} (h : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {m : ℝ}, 1 ≤ m → ∀ w : Site n → ℝ,
      (∀ x, w x ≤ spacing n^2) → ∀ i j, ‖point i - point j‖ ≤ δ →
        ∑ x, w x * (green m i x ^ 3 * |green m i x - green m j x|) ≤ ε := by
  have p : 0 < bound₃ := by have := GreenPowers.pos 2; unfold bound₃; positivity
  obtain ⟨δ,b,v⟩ := uniform (div_pos h p)
  refine ⟨δ,b,?_⟩
  intro n m a w u i j k
  refine (cubic a u i j).trans ?_
  rw [mul_comm]
  exact (le_div_iff₀ p).mp (v a i j k)

end
end Theory.GreenContinuity
