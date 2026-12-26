import Mathlib
import math.Irreducible

/-!
# Uniform bounds for indexed ratios

For a possibly infinite family, a finite bound on distance divided by
elapsed time is equivalent to two conditions. Distance vanishes when
elapsed time vanishes, and the set of ratios is bounded above. The
second condition is automatic for finite data.
-/
namespace Theory.SpeedBounds
open Set
open scoped NNReal
variable {I J : Type*} (t : I → J → ℝ) (d : I → J → ℝ≥0)

theorem criterion :
    (∃ c : ℝ, 0 < c ∧ ∀ i j, (d i j : ℝ) ≤ c * |t i j|) ↔
    (∀ i j, t i j = 0 → d i j = 0) ∧
      BddAbove (range fun z : I × J => (d z.1 z.2 : ℝ) / |t z.1 z.2|) := by
  constructor
  · rintro ⟨c,hc,bound⟩
    refine ⟨fun i j hz => ?_, c, ?_⟩
    · have h := bound i j
      rw [hz,abs_zero,mul_zero] at h
      exact NNReal.coe_eq_zero.mp (le_antisymm h (d i j).coe_nonneg)
    · rintro _ ⟨⟨i,j⟩,rfl⟩
      change (d i j : ℝ) / |t i j| ≤ c
      by_cases h : t i j = 0
      · simpa [h] using hc.le
      exact (div_le_iff₀ (abs_pos.mpr h)).mpr (bound i j)
  · rintro ⟨zero, c,hc⟩
    refine ⟨max 1 c,lt_of_lt_of_le one_pos (le_max_left _ _),fun i j => ?_⟩
    by_cases h : t i j = 0
    · simp [h,zero i j h]
    apply (div_le_iff₀ (abs_pos.mpr h)).mp
    exact le_trans (hc (mem_range_self (i,j))) (le_max_right _ _)

theorem finite_criterion [Finite I] [Finite J] :
    (∃ c : ℝ, 0 < c ∧ ∀ i j, (d i j : ℝ) ≤ c * |t i j|) ↔
    ∀ i j, t i j = 0 → d i j = 0 :=
  (criterion t d).trans (and_iff_left (finite_range _).bddAbove)

/-- Infinitely many positive times can have unbounded speed ratios. -/
theorem unbounded :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (n : ℝ) ≤ c * |(1 : ℝ)| := by
  rintro ⟨c,_,b⟩
  obtain ⟨n,hn⟩ := exists_nat_gt c
  exact hn.not_ge (by simpa using b n)

end Theory.SpeedBounds

namespace Theory.TransportedTests

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Pulling a test back by the inverse change of coordinates exactly
cancels the change on the state. -/
theorem evaluation (f : V ≃ₗ[ℝ] W) (e : Module.Dual ℝ V) (x : V) :
    (e.comp f.symm.toLinearMap) (f x) = e x := by simp

end Theory.TransportedTests
