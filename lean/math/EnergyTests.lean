import math.FiniteGap
import math.TrialBounds
import math.StaticExperiments

/-!
# Spectral tests for field and action models

The energy floor is per generator. Keep the generator fixed as the
number of copies or the amplitude of a classical trial grows. An
additive offset or a sublinear error in the copy energy is harmless.
-/
namespace Theory.EnergyTests
noncomputable section
open Set Filter Topology

section Quadratic
open FiniteGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (j : E)

/-- A lower bound on a quadratic form on the whole space forces a
zero lower bound. No topology or compactness of the spectrum is used. -/
theorem quadratic_iff :
    BddBelow (range fun x => inner ℝ (B x) x) ↔ ∀ x, 0 ≤ inner ℝ (B x) x := by
  apply TrialBounds.lower_iff
  intro x n
  refine ⟨Real.sqrt n • x, ?_⟩
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- A bounded-below quadratic energy with a source must be flat along
every null direction. -/
def sourced (x : E) : ℝ := inner ℝ (B x) x - 2 * inner ℝ j x

theorem source_constraints (symm : B.IsSymmetric)
    (lower : BddBelow (range (sourced B j))) :
    Stable B ∧ j ∈ (LinearMap.ker B)ᗮ := by
  obtain ⟨L, hL⟩ := lower
  have le (x : E) : L ≤ inner ℝ (B x) x - 2 * inner ℝ j x := hL (mem_range_self x)
  refine ⟨⟨symm, (quadratic_iff B).mp ⟨L, ?_⟩⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have h := le (-x)
    rw [map_neg, inner_neg_left, inner_neg_right, inner_neg_right] at h
    linarith [le x]
  · rw [Submodule.mem_orthogonal]
    intro x hx
    rw [real_inner_comm]
    by_contra hn
    let t := (1 - L) / (2 * inner ℝ j x)
    have e : t * (2 * inner ℝ j x) = 1 - L := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hn)
    have bad := le (t • x)
    rw [map_smul, LinearMap.mem_ker.mp hx, smul_zero, inner_zero_left,
      real_inner_smul_right] at bad
    linarith

/-- The minimum is unchanged by adding a zero mode. -/
theorem source_difference (symm : B.IsSymmetric) {y : E} (hy : B y = j) (x : E) :
    sourced B j x - sourced B j y = inner ℝ (B (x-y)) (x-y) := by
  rw [sourced, sourced, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    symm x y, hy, real_inner_comm j x]
  ring

theorem source_minimum (h : Stable B) {y : E} (hy : B y = j) :
    IsLeast (range (sourced B j)) (sourced B j y) ∧
      ∀ x, sourced B j x = sourced B j y ↔ B x = j := by
  refine ⟨⟨mem_range_self _, ?_⟩, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact sub_nonneg.mp ((source_difference B j h.symmetric hy x).symm ▸ h.floor (x-y))
  · rw [← sub_eq_zero, source_difference B j h.symmetric hy, zero_cost B h, map_sub,
      sub_eq_zero, hy]

/-- In finite dimension, boundedness below is equivalent to stability
and solvability of the linear field equation. The source need not see
all modes and the operator need not be invertible. -/
theorem source_iff [FiniteDimensional ℝ E] (symm : B.IsSymmetric) :
    BddBelow (range (sourced B j)) ↔ Stable B ∧ ∃ y, B y = j := by
  constructor
  · intro h
    obtain ⟨hs, hj⟩ := source_constraints B j symm h
    rw [← symm.orthogonal_range, Submodule.orthogonal_orthogonal] at hj
    exact ⟨hs, hj⟩
  · rintro ⟨hs, y, hy⟩
    exact ⟨_, (source_minimum B j hs hy).1.2⟩
end Quadratic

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
