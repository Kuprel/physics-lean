import math.PacketLocalization

/-!
# Concentration against a fixed measure

In the compact metric setting null singletons suffice to split every
measurable set of positive mass. A pulse of fixed mass squeezed into
smaller balls has divergent squared integral. Estimates on the integrated
generator can therefore be useful even when an L² bound is impossible.
-/
namespace Theory.PacketLocalization
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter Topology Set

variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ] [NullSingletonClass μ]

theorem subdivide {s : Set Y} (m : MeasurableSet s) (h : 0 < μ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s := by
  have b : μ.restrict s ≠ 0 := by
    intro a
    have e := congrArg (fun ν : Measure Y => ν univ) a
    exact h.ne' (by simpa using e)
  obtain ⟨x,hx⟩ := Measure.nonempty_support b
  obtain ⟨U,f,k,p⟩ := ({x} : Set Y).exists_isOpen_lt_of_lt (μ s)
    (μ := μ) (by simpa using h)
  have q := (Measure.mem_support_iff_forall x).mp hx U (k.mem_nhds (f (mem_singleton x)))
  rw [Measure.restrict_apply k.measurableSet] at q
  exact ⟨U ∩ s,inter_subset_right,k.measurableSet.inter m,q,
    (measure_mono inter_subset_left).trans_lt p⟩

theorem small_ball (μ : Measure Y) [IsFiniteMeasure μ] [NullSingletonClass μ] (a : Y) :
    Tendsto (fun n => μ.real (ball a (radius n))) atTop (𝓝 0) := by
  apply (ENNReal.tendsto_toReal_zero_iff (fun n => measure_ne_top μ (ball a (radius n)))).mpr
  refine tendsto_order.mpr ⟨fun _ h => absurd h (not_lt_of_ge bot_le),?_⟩
  intro r p
  obtain ⟨U,s,k,f⟩ := ({a} : Set Y).exists_isOpen_lt_of_lt r (μ := μ) (by simpa)
  obtain ⟨δ,d,e⟩ := Metric.mem_nhds_iff.mp (k.mem_nhds (s (mem_singleton a)))
  filter_upwards [shrinks.eventually (gt_mem_nhds d)] with n h
  exact (measure_mono ((ball_subset_ball (le_of_lt h)).trans e)).trans_lt f

variable {a : Y} (w : Weights μ a)

omit [NullSingletonClass μ] in
theorem Weights.second_moment (n : ℕ) (r : ℝ) :
    2*r ≤ (∫ y, w.val n y ^ 2 ∂μ) + μ.real (ball a (radius n)) * r^2 := by
  let U := ball a (radius n)
  have eq : ∫ y in U, w.val n y ∂μ = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun y h =>
      w.outside n y (le_of_not_gt h)), w.mass]
  have i : Integrable (fun y => w.val n y ^ 2) μ :=
    ((w.regular n).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have c : Integrable (fun _ : Y => r^2) (μ.restrict U) := integrable_const _
  have v := integral_mono (((w.integrable n).restrict (s := U)).const_mul (2*r))
    (i.restrict.add c) (fun y => show 2*r*w.val n y ≤ w.val n y^2 + r^2 from
      by nlinarith [sq_nonneg (w.val n y - r)])
  rw [integral_const_mul,eq,mul_one,integral_add' i.restrict c,setIntegral_const,smul_eq_mul] at v
  exact v.trans (add_le_add_left (setIntegral_le_integral i
    (Eventually.of_forall fun _ => sq_nonneg _)) _)

theorem Weights.concentrates :
    Tendsto (fun n => ∫ y, w.val n y ^ 2 ∂μ) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have h := (small_ball μ a).mul_const ((|M|+1)^2)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have p : μ.real (ball a (radius n)) * (|M| + 1)^2 < 1 := hn
  linarith [w.second_moment n (|M|+1),le_abs_self M,abs_nonneg M]

end
end Theory.PacketLocalization
