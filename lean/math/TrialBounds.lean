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

section Scaling
open Filter Topology
variable {J : Type*} {l : Filter J} {scale cost : J → ℝ} {x : ℝ}

/-- A lower bound survives division by any scale diverging to positive
infinity. A comparison along cofinally many indices is enough. -/
theorem rate_nonnegative (lower : BddBelow S) (large : Tendsto scale l atTop)
    (trial : ∃ᶠ i in l, ∃ e ∈ S, e ≤ cost i)
    (rate : Tendsto (fun i => cost i / scale i) l (𝓝 x)) : 0 ≤ x := by
  obtain ⟨L, hL⟩ := lower
  apply le_of_tendsto_of_tendsto_of_frequently (large.const_div_atTop L) rate
  apply (trial.and_eventually (large.eventually (eventually_gt_atTop 0))).mono
  rintro i ⟨⟨e, he, le⟩, hi⟩
  exact div_le_div_of_nonneg_right ((hL he).trans le) hi.le

/-- A different offset, excess and subsequence may be used on each ray. -/
theorem slope_of_trials (lower : BddBelow S) (large : Tendsto scale l atTop)
    (offset : ℝ) (error : J → ℝ)
    (small : Tendsto (fun i => error i / scale i) l (𝓝 0))
    (trial : ∃ᶠ i in l, ∃ e ∈ S, e ≤ offset + scale i * x + error i) : 0 ≤ x := by
  refine rate_nonnegative lower large trial ?_
  have h := ((large.const_div_atTop offset).add (tendsto_const_nhds (x := x))).add small
  rw [zero_add, add_zero] at h
  apply h.congr'
  filter_upwards [large.eventually (eventually_gt_atTop 0)] with i hi
  have ne : scale i ≠ 0 := hi.ne'
  field_simp

theorem quadratic_nonnegative {c L : ℝ}
    (bound : ∃ᶠ t : ℝ in atTop, L ≤ x * t^2 + c) : 0 ≤ x := by
  have large := tendsto_pow_atTop (by decide : 2 ≠ 0) (α := ℝ)
  apply slope_of_trials (S := Ici L) bddBelow_Ici large c (fun _ => 0) (by simp)
  exact bound.mono fun t ht => ⟨L, self_mem_Ici, by simpa [mul_comm, add_comm] using ht⟩
end Scaling

/-- A stepped variational test can determine the exact floor without
requiring an eigenvalue or even a closed set of attainable values. -/
theorem floor_iff_approximate (lower : BddBelow S) (ne : S.Nonempty) (c : ℝ) :
    sInf S ≤ c ↔ ∀ ε : ℝ, 0 < ε → ∃ e ∈ S, e ≤ c + ε := by
  constructor
  · intro h ε hε
    obtain ⟨e, he, lt⟩ := exists_lt_of_csInf_lt ne (h.trans_lt (lt_add_of_pos_right c hε))
    exact ⟨e, he, lt.le⟩
  · intro h
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨e, he, le⟩ := h ε hε
    exact (csInf_le lower he).trans le

/-- Approximation does not force the threshold to be attained. -/
theorem open_counterexample :
    (∀ ε : ℝ, 0 < ε → ∃ e ∈ Ioi (0:ℝ), e ≤ 0 + ε) ∧
    ¬ ∃ e ∈ Ioi (0:ℝ), e ≤ 0 := by
  exact ⟨fun ε h => ⟨ε,h,by simp⟩,fun ⟨_,h,le⟩ => (not_le.mpr (mem_Ioi.mp h)) le⟩
end Theory.TrialBounds
