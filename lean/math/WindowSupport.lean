import Mathlib
import math.Irreducible

/-!
# What compact window tests say about an integrable signal

An arbitrary Borel count may be infinite on compact sets. An integrable
amplitude nonetheless has finite counts above each positive threshold.
If all compact windows give nonnegative integrals of a continuous
observable, its negative region cannot carry any of that amplitude.
-/
namespace Theory.WindowSupport
open MeasureTheory Set
open scoped ENNReal
variable {X E : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
  {μ : Measure X} {f : X → ℝ}

/-- Only compact windows with finite count are needed. The conclusion
applies even to a nonmeasurable subset of the negative region. -/
theorem null_negative (hf : Continuous f)
    (lowest : ∀ K, IsCompact K → μ K < ∞ → 0 ≤ ∫ x in K, f x ∂μ)
    {s : Set X} (fin : μ s < ∞) (neg : ∀ x ∈ s, f x < 0) : μ s = 0 := by
  let t := toMeasurable μ s ∩ {x | f x < 0}
  have st : s ⊆ t := fun x hx => ⟨subset_toMeasurable μ s hx,neg x hx⟩
  have mt : MeasurableSet t :=
    (measurableSet_toMeasurable μ s).inter (isOpen_lt hf continuous_const).measurableSet
  have ft : μ t < ∞ := (measure_mono inter_subset_left).trans_lt (by
    rw [measure_toMeasurable]; exact fin)
  let : IsFiniteMeasure (μ.restrict t) := isFiniteMeasure_restrict.mpr ft.ne
  by_contra ne
  have ht : 0 < μ.restrict t t := by
    rw [Measure.restrict_apply_self]
    exact (pos_iff_ne_zero.mpr ne).trans_le (measure_mono st)
  obtain ⟨K,sub,hK,pos⟩ := mt.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) ht
  rw [Measure.restrict_apply hK.measurableSet,inter_eq_self_of_subset_left sub] at pos
  have finite : μ K < ∞ := (measure_mono sub).trans_lt ft
  have good : IntegrableOn (fun x => -f x) K μ := by
    obtain ⟨M,bound⟩ := hK.exists_bound_of_continuousOn hf.neg.continuousOn
    exact Measure.integrableOn_of_bounded finite.ne hf.neg.aestronglyMeasurable
      ((ae_restrict_mem hK.measurableSet).mono fun x hx => bound x hx)
  have sign : ∀ x ∈ K, 0 < -f x := fun x hx => neg_pos.mpr (sub hx).2
  have bad : 0 < ∫ x in K, -f x ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem hK.measurableSet).mono fun x hx => (sign x hx).le) good]
    exact pos.trans_le (measure_mono fun x hx => ⟨(sign x hx).ne',hx⟩)
  rw [integral_neg] at bad
  exact (lowest K hK finite).not_gt (neg_pos.mp bad)

/-- A lower bound on each compact window localizes the visible part of
the measure, without any local finiteness hypothesis on the whole count. -/
theorem nonnegative_on_signal (hf : Continuous f)
    (lowest : ∀ K, IsCompact K → μ K < ∞ → 0 ≤ ∫ x in K, f x ∂μ)
    {w : X → E} (hw : Integrable w μ) : ∀ᵐ x ∂μ, w x ≠ 0 → 0 ≤ f x := by
  have each (n : ℕ) : ∀ᵐ x ∂μ, 1 / ((n:ℝ)+1) ≤ ‖w x‖ → 0 ≤ f x := by
    rw [ae_iff]
    apply null_negative hf lowest
    · refine (measure_mono ?_).trans_lt
        (hw.measure_norm_ge_lt_top (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity))
      intro x hx
      exact Classical.not_imp.mp hx |>.1
    · intro x hx
      exact lt_of_not_ge (Classical.not_imp.mp hx).2
  filter_upwards [ae_all_iff.mpr each] with x hx h
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr h)
  exact hx n hn.le

end Theory.WindowSupport
