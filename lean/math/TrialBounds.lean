import math.RepeatedSamples

/-!
# Lower bounds transferred by trials

A uniform tolerance suffices to transfer a lower bound. A closed set is
only needed to exhibit a particular point below the exact threshold.
-/
namespace Theory.TrialBounds
open Set

/-- An arbitrarily accurate upper comparison suffices even when
the trial energy itself is outside the spectrum. -/
theorem threshold {S : Set ℝ} (closed : IsClosed S) (c : ℝ)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ e ∈ S, e ≤ c + ε) :
    ∃ e ∈ S, e ≤ c := by
  by_cases h : ∃ e ∈ S, e ≤ c
  · exact h
  push Not at h
  refine ⟨c,closed.closure_subset ?_,le_rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨e,he',bound⟩ := approx (ε/2) (half_pos he)
  refine ⟨e,he',?_⟩
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr (h e he'))]
  linarith

variable {X : Type*} {S : Set ℝ} {f : X → ℝ} {a : ℝ}

theorem lower_of_trials (lower : BddBelow S)
    (trials : ∀ x, ∃ e ∈ S, e ≤ a + f x) : BddBelow (range f) := by
  obtain ⟨l,hl⟩ := lower
  refine ⟨l-a,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨e,he,le⟩ := trials x
  linarith [show l ≤ e from hl he]

theorem lower_of_approximation (lower : BddBelow S)
    (trials : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ e ∈ S, e ≤ a + f x + ε) :
    BddBelow (range f) := by
  apply lower_of_trials (a := a+1) lower
  intro x
  obtain ⟨e,he,le⟩ := trials x 1 one_pos
  exact ⟨e,he,by linarith⟩

theorem lower_iff {f : X → ℝ} (scale : ∀ x, ∀ n : ℕ, ∃ y, f y = n * f x) :
    BddBelow (range f) ↔ ∀ x, 0 ≤ f x := by
  refine ⟨fun lower x => ?_, fun h => ⟨0,?_⟩⟩
  · apply RepeatedSamples.slope_nonnegative (offset := 0) lower
    intro n ε he
    obtain ⟨y,hy⟩ := scale x n
    refine ⟨n,le_rfl,f y,mem_range_self _,?_⟩
    rw [hy, zero_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (Nat.cast_nonneg _)
  · rintro _ ⟨x,rfl⟩
    exact h x

/-- Approximation does not force the threshold to be attained. -/
theorem open_counterexample :
    (∀ ε : ℝ, 0 < ε → ∃ e ∈ Ioi (0:ℝ), e ≤ 0 + ε) ∧
    ¬ ∃ e ∈ Ioi (0:ℝ), e ≤ 0 := by
  exact ⟨fun ε h => ⟨ε,h,by simp⟩,fun ⟨_,h,le⟩ => (not_le.mpr (mem_Ioi.mp h)) le⟩
end Theory.TrialBounds
