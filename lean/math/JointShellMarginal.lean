import math.JointShellPair

/-!
# The mass law of the physical point vector

Smoothing changes the invariant mass distribution by a strictly
positive factor on the nonnegative half-line. In particular it
preserves exactly the sets that the trace misses.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {D : Data X} {μ : Measure ℝ} {F : ℝ → ℝ}
  {k n : ℕ} {s t : ℝ} {w : X → ℝ}

open MassProfile

def smoothed (μ : Measure ℝ) := μ.withDensity fun m => ENNReal.ofReal (kernel 1 m)

theorem kernel_meas : Measurable (kernel 1) := by
  rw [← RadialShell.zero_kernel]
  exact (RadialShell.kernel_measurable _ _).measurable

theorem smoothed_null (d : MassUV.Law F μ) (B : Set ℝ) :
    smoothed μ B = 0 ↔ μ B = 0 := by
  rw [smoothed,withDensity_apply_eq_zero kernel_meas.ennreal_ofReal]
  constructor
  · intro q
    refine measure_mono_null (t:=Iio 0 ∪ _) ?_ (measure_union_null d.support q)
    intro x h
    rcases lt_or_ge x 0 with e|e
    · exact Or.inl e
    exact Or.inr ⟨(ENNReal.ofReal_pos.mpr (kernel_pos e le_rfl)).ne',h⟩
  exact fun p => measure_mono_null inter_subset_right p

theorem smoothed_singleton (μ : Measure ℝ) (m : ℝ) :
    smoothed μ {m} = ENNReal.ofReal (kernel 1 m) * μ {m} := by
  rw [smoothed,withDensity_apply _ (measurableSet_singleton _),lintegral_singleton]

theorem integrate_energy [SFinite μ] (d : MassUV.Law F μ) :
    (shells μ).map Prod.fst = smoothed μ := by
  ext B u
  rw [Measure.map_apply measurable_fst u,shells,withDensity_apply _ (measurable_fst u),
    ← prod_univ,← Measure.restrict_prod_eq_prod_univ,smoothed,withDensity_apply _ u,
    lintegral_prod _ (density_meas _ _).ennreal_ofReal.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (MassLaplace.supported.mp d.support)] with m p
  rw [← ofReal_integral_eq_lintegral_ofReal (slice_finite 0 zero_lt_one p)
    (ae_of_all _ fun _ => density_nonneg _ _ _),slice_integral,Nat.mul_zero,pow_zero,one_mul]

theorem mass_law [SFinite μ] (a : Reads D F) (d : MassUV.Law F μ) :
    D.law.map D.mass = smoothed μ := by
  rw [← integrate_energy d,← pair_law a d,Data.pairs,
    Measure.map_map measurable_fst (D.mass_meas.prodMk D.energy)]
  rfl

end
end Theory.JointShell
