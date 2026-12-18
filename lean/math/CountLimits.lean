import math.CountEntropy

/-!
# Almost sure entropy rates of the cells and a probability corollary
-/
namespace Theory.CountCells
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology Classical
noncomputable section

theorem overhead : Tendsto (fun n : ℕ => log (n+1)/n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  simpa [Function.comp_def] using h

theorem mass_rate {k : ℕ → ℕ} (h : ∀ n, k n ≤ n) {p : ℝ}
    (hk : Tendsto (fun n : ℕ => (k n : ℝ)/n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => log (mass n (k n))/n) atTop (𝓝 (binEntropy p - log 2)) := by
  have b := (binEntropy_continuous.tendsto p).comp hk
  have a : Tendsto (fun n : ℕ => log (n.choose (k n)) / n) atTop (𝓝 (binEntropy p)) := by
    have lower := b.sub overhead
    rw [sub_zero] at lower
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower b ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      simp only [Function.comp_apply]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
      linarith [(log_card (h n)).1]
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hn',mul_comm]
      exact (log_card (h n)).2
  refine (a.sub (tendsto_const_nhds (x := log 2))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [log_mass (h n),sub_div,mul_div_cancel_left₀ _ hn'.ne']

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem almost_sure_rate {A : Set X} (ha : MeasurableSet A) :
    ∀ᵐ x ∂iid μ, Tendsto (fun n => log (mass n (tally n A x))/n)
      atTop (𝓝 (binEntropy (μ.real A) - log 2)) := by
  filter_upwards [frequency μ ha] with x h
  exact mass_rate (fun n => tally_le n A x) h

theorem probability_one {S : ℕ → Set X} (hs : ∀ n, MeasurableSet (S n))
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ S n) :
    Tendsto (fun n => μ.real (S n)) atTop (𝓝 1) := by
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => (S n).indicator (1 : X → ℝ) x) atTop (𝓝 1) := by
    filter_upwards [h] with x hx
    exact tendsto_const_nhds.congr' (hx.mono fun n hn => (indicator_of_mem hn _).symm)
  have d := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n => (S n).indicator (1 : X → ℝ)) (f := fun _ => (1:ℝ))
    (fun _ => 1) (fun n => (measurable_one.indicator (hs n)).aestronglyMeasurable)
    (integrable_const _) (by
      intro n
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ S n <;> simp [hx]) hlim
  simp_rw [integral_indicator_one (hs _)] at d
  simpa using d

end
end Theory.CountCells
