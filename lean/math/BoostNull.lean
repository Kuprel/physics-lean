import math.BoostDerivative

/-!
# Null sets of positive energy along a boost orbit

On each branch use the derivative formula for the measure of an
image. The sole possible critical point is negligible. The zero
four-vector never enters the positive axis.
-/
namespace Theory.BoostAxis
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

theorem branch_null {f d : ℝ → ℝ} {s : Set ℝ}
    (c : Continuous d) (k : ∀ x, HasDerivAt f (d x) x) (m : MeasurableSet s)
    (j : InjOn f s) (q : ∀ x ∈ s, d x ≠ 0) (u : volume (f '' s) = 0) :
    volume s = 0 := by
  have z := lintegral_image_eq_lintegral_abs_deriv_mul m
    (fun x _ => (k x).hasDerivWithinAt) j (fun _ => 1)
  simp only [setLIntegral_one,u,mul_one] at z
  have a := (lintegral_eq_zero_iff c.abs.measurable.ennreal_ofReal).mp z.symm
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [(ae_restrict_iff' m).mp a] with x hx h
  exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (q x h))).ne' (hx h)

variable {p : V}

theorem orbit_null (a : future p) (h : 0 < p 3)
    {S : Set ℝ} (m : MeasurableSet S) (u : volume S = 0) :
    volume {s | energy s p ∈ S} = 0 := by
  let f (s : ℝ) := energy s p
  have c : Continuous (velocity p) := continuous_iff_continuousAt.mpr fun x =>
    (velocity_deriv p x).continuousAt
  have b : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (energy_deriv p x).continuousAt
  have w : MeasurableSet (f ⁻¹' S) := b.measurable m
  have v : volume {s | velocity p s = 0} = 0 := by
    apply Set.Subsingleton.measure_zero
    intro x hx y hy
    exact (velocity_increasing a h).injective
      ((show velocity p x = 0 from hx).trans (show velocity p y = 0 from hy).symm)
  have l : volume (f ⁻¹' S ∩ {s | velocity p s < 0}) = 0 := by
    apply branch_null c (energy_deriv p) (w.inter (measurableSet_lt c.measurable measurable_const))
      _ (fun _ r => ne_of_lt r.2) (measure_mono_null
        (image_subset_iff.mpr inter_subset_left) u)
    intro x hx y hy e
    rcases lt_trichotomy x y with r|r|r
    · exact False.elim ((lt_asymm hy.2) (equal_values a h r e).2)
    · exact r
    exact False.elim ((lt_asymm hx.2) (equal_values a h r e.symm).2)
  have r : volume (f ⁻¹' S ∩ {s | 0 < velocity p s}) = 0 := by
    apply branch_null c (energy_deriv p) (w.inter (measurableSet_lt measurable_const c.measurable))
      _ (fun _ z => ne_of_gt z.2) (measure_mono_null
        (image_subset_iff.mpr inter_subset_left) u)
    intro x hx y hy e
    rcases lt_trichotomy x y with t|t|t
    · exact False.elim ((lt_asymm hx.2) (equal_values a h t e).1)
    · exact t
    exact False.elim ((lt_asymm hy.2) (equal_values a h t e.symm).1)
  apply measure_mono_null _ (measure_union_null v (measure_union_null l r))
  intro s hs
  rcases lt_trichotomy (velocity p s) 0 with k|k|k
  · exact .inr (.inl ⟨hs,k⟩)
  · exact .inl k
  exact .inr (.inr ⟨hs,k⟩)

end
end Theory.BoostAxis
