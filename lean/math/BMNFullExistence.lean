import math.BMNFullLimit

/-!
# Existence in the original two-loop word spectrum at fixed coupling
-/
namespace Theory.PlaneWave.FullTrace
noncomputable section
set_option autoImplicit false

open Comparison Filter Topology Set
variable {g : ℝ} {n : ℕ}

/-- Pointwise control for every converging sequence gives control
throughout a shrinking interval. -/
theorem shrinking {a b : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c))
    (hb : Tendsto b atTop (𝓝 c)) (le : ∀ᶠ i in atTop, a i ≤ b i)
    {P : ℕ → ℝ → Prop}
    (h : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 c) → ∀ᶠ i in atTop, P i (u i)) :
    ∀ᶠ i in atTop, ∀ x ∈ Icc (a i) (b i), P i x := by
  classical
  let bad (i : ℕ) := ∃ x ∈ Icc (a i) (b i), ¬ P i x
  let u (i : ℕ) := if t : bad i then t.choose else a i
  have m : ∀ᶠ i in atTop, u i ∈ Icc (a i) (b i) := by
    filter_upwards [le] with i hi
    unfold u
    split
    · rename_i t
      exact t.choose_spec.1
    · exact ⟨le_rfl,hi⟩
  have l := tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
    (m.mono fun _ hi => hi.1) (m.mono fun _ hi => hi.2)
  filter_upwards [h u l] with i hi
  intro x hx
  by_contra k
  have d : bad i := ⟨x,hx,k⟩
  rw [show u i = d.choose from dite_eq_left d] at hi
  exact d.choose_spec.2 hi

theorem scalar_continuous {J : ℕ} {e : ℝ} (r : Regular J g n e) :
    ContinuousAt (scalar J g n) e := by
  have a : ContinuousAt (feedback J g n) e := by
    apply ContinuousAt.mul continuousAt_const
    unfold ContinuousAt
    refine tendsto_finsetSum _ ?_
    intro i _
    by_cases h : i.val = n
    · simp only [channel,ite_eq_left h]
      exact tendsto_const_nhds
    simp only [channel,ite_eq_right h]
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (r _ (within i) h)).tendsto
  exact ((continuousAt_id.sub continuousAt_const).mul
    (continuousAt_const.sub a)).add continuousAt_const

theorem select {P : ℕ → ℝ → Prop} (h : ∀ᶠ J in atTop, ∃ y, P J y) :
    ∃ e : ℕ → ℝ, ∀ᶠ J in atTop, P J (e J) := by
  classical
  let e (J : ℕ) := if u : ∃ y, P J y then u.choose else 0
  refine ⟨e,?_⟩
  filter_upwards [h] with J hJ
  simp only [e,dite_eq_left hJ]
  exact hJ.choose_spec

theorem exists_root (hg : 0 < g) (hi : Isolated g n) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 (leading g n)) ∧
      ∀ᶠ J in atTop, scalar J g n (e J) = 0 := by
  let a := trialPoint g n (after g n - 1)
  let b := trialPoint g n (after g n + 1)
  have ha : Tendsto a atTop (𝓝 (leading g n)) := trial_limit _ _ _
  have hb : Tendsto b atTop (𝓝 (leading g n)) := trial_limit _ _ _
  have le : ∀ᶠ i in atTop, a i ≤ b i := by
    apply Eventually.of_forall
    intro i
    unfold a b trialPoint
    gcongr
    linarith
  have u := shrinking ha hb le (P := fun J x => Regular J g n x)
    (fun _ he => regular_eventually hg hi he)
  have t : ∀ᶠ J in atTop, ∃ y, y ∈ Icc (a J) (b J) ∧ scalar J g n y = 0 := by
    filter_upwards [u,le,(trial_sign hg hi (after g n-1)).eventually (gt_mem_nhds
      (by linarith : 2*(after g n-1-after g n) < 0)),
      (trial_sign hg hi (after g n+1)).eventually (lt_mem_nhds
      (by linarith : 0 < 2*(after g n+1-after g n)))] with J hJ l s t
    have x : scalar J g n (a J) ≤ 0 :=
      (neg_of_mul_neg_right (show J*scalar J g n (a J) < 0 from s) (Nat.cast_nonneg _)).le
    have y : 0 ≤ scalar J g n (b J) :=
      (pos_of_mul_pos_right (show 0 < J*scalar J g n (b J) from t) (Nat.cast_nonneg _)).le
    exact intermediate_value_Icc l (fun _ k => (scalar_continuous (hJ _ k)).continuousWithinAt)
      (show (0:ℝ) ∈ Icc _ _ from ⟨x,y⟩)
  obtain ⟨e,k⟩ := select t
  exact ⟨e,tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
    (k.mono fun _ h => h.1.1) (k.mono fun _ h => h.1.2),k.mono fun _ h => h.2⟩

theorem full_level (hg : 0 < g) (hi : Isolated g n) :
    ∃ e : ℕ → ℝ, (∀ᶠ J in atTop, Actual J g (e J)) ∧
      Tendsto e atTop (𝓝 (leading g n)) ∧
      Tendsto (fun J : ℕ => J*(e J-leading g n)) atTop (𝓝 (after g n)) := by
  obtain ⟨e,he,r⟩ := exists_root hg hi
  have a : ∀ᶠ J in atTop, Actual J g (e J) := by
    filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2*n),regular_eventually hg hi he,
      denominator_nonzero hg hi he,r] with J hJ hn q u v
    exact level_of_root hJ hn q u v
  exact ⟨e,a,he,actual_rate hg hi he a⟩

end
end Theory.PlaneWave.FullTrace
