import math.FiniteGap
import math.StaticExperiments

/-!
# Spectral tests for field and action models

The floor in A22 is per generator. Keep the generator fixed as the
number of copies or the amplitude of a classical trial grows. An
additive offset or a sublinear error in the copy energy is harmless.
-/
namespace Theory.EnergyTests
noncomputable section
open Set Filter Topology

variable {G : Type*} {s : G → Set ℝ}

/-- Absolute convergence for every pair of unit-interval rescalings
is equivalent to a single test at the unscaled point. -/
theorem expansion {I : Type*} (a : I → ℂ) (d k : I → ℕ) :
    (∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      Summable (fun i => ‖(t ^ d i * u ^ k i) • a i‖)) ↔
      Summable (fun i => ‖a i‖) := by
  constructor
  · intro h
    simpa using h 1 ⟨zero_le_one,le_rfl⟩ 1 ⟨zero_le_one,le_rfl⟩
  · intro h t ht u hu
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ h
    intro i
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg hu.1 _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀
      (pow_le_one₀ ht.1 ht.2) (pow_nonneg hu.1 _) (pow_le_one₀ hu.1 hu.2))
end
end Theory.EnergyTests
