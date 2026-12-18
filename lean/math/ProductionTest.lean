import math.EntropySignals

/-!
# Exactly what the entropy production and response tests constrain

A binary experiment and a freely chosen positive gain can realize every
nonnegative deficit. The response test with a freely varying comparison
function is therefore equivalent to a one-sided derivative bound at a
differentiable point. Neither result supplies the sign of a measured
deficit or a derivative bound for an arbitrary flux.
-/
namespace Theory.EntropyReadings
noncomputable section
open Real Filter Topology Shannon SealedReadings

private def exchange : Probe where
  n := 2
  p := ![1/4,3/4]
  q := ![3/4,1/4]
  positive i := by fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_two]
  reference := by norm_num [Fin.sum_univ_two]

private theorem exchange_gap : 0 < exchange.cost - exchange.change := by
  have h : log (1/4) < log (3/4) := log_lt_log (by norm_num) (by norm_num)
  let p : Fin 2 → ℝ := ![1/4,3/4]
  let q : Fin 2 → ℝ := ![3/4,1/4]
  change 0 < (∑ i : Fin 2, (q i - p i) * log (q i)) - (shannon 1 p - shannon 1 q)
  simp only [shannon,Fin.sum_univ_two,p,q,Matrix.cons_val_zero,Matrix.cons_val_one]
  linarith

private def unchanged : Probe where
  n := 2
  p := ![1/2,1/2]
  q := ![1/2,1/2]
  positive i := by fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_two]
  reference := by norm_num [Fin.sum_univ_two]

/-- No limit or growing alphabet is needed if the gain is unconstrained. -/
theorem binary_gap {d : ℝ} (hd : 0 ≤ d) :
    ∃ p : Probe, p.n = 2 ∧ ∃ u : ℝ, exp u * (p.cost - p.change) = d := by
  rcases hd.eq_or_lt with h|h
  · exact ⟨unchanged,rfl,0,by simp [← h,Probe.cost,Probe.change,unchanged]⟩
  · refine ⟨exchange,rfl,log (d / (exchange.cost - exchange.change)),?_⟩
    rw [exp_log (div_pos h exchange_gap),div_mul_cancel₀ _ exchange_gap.ne']

theorem production_iff (d : ℝ) : productionTest d ↔ 0 ≤ d := by
  refine ⟨second_law,fun h => ?_⟩
  obtain ⟨p,_,u,eq⟩ := binary_gap h
  apply (gap_iff d).mpr
  exact ⟨fun _ => p,fun _ => u,eq ▸ tendsto_const_nhds⟩

/-- At a differentiable point an admissible comparison can be
constructed from the secant slope and the slack in the rate bound. -/
theorem response_iff {s : ℝ → ℝ} {x d k : ℝ} (der : HasDerivAt s d x) :
    (∃ b : ℝ → ℝ, Tendsto b (𝓝[>] 0) (𝓝 k) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), productionTest (h * b h - (s (x+h) - s x))) ↔ d ≤ k := by
  constructor
  · rintro ⟨b,lim,gaps⟩
    exact rate_of_gaps der lim gaps
  · intro hd
    refine ⟨fun h => h⁻¹ • (s (x+h) - s x) + (k-d),?_,?_⟩
    · simpa only [add_sub_cancel] using der.tendsto_slope_zero_right.add_const (k-d)
    filter_upwards [self_mem_nhdsWithin] with h pos
    have hp : 0 < h := pos
    rw [production_iff,smul_eq_mul,mul_add,mul_inv_cancel_left₀ hp.ne',
      add_sub_cancel_left]
    exact mul_nonneg hp.le (sub_nonneg.mpr hd)

/-- A relative entropy comparison can always be supplied for a cut when
the computed production is a nonnegative weighted sum of gaps. -/
theorem production_of_mixture {ι : Type*} (s : Finset ι) (p : ι → Probe)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    productionTest (∑ i ∈ s, w i * ((p i).cost - (p i).change)) := by
  apply (production_iff _).mpr
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sub_nonneg.mpr (relative _))

end
end Theory.EntropyReadings
