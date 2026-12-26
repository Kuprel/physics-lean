import math.FluxDisk
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Polar integration over an edge deformation

A continuous squared radial function determines a binary region.
For a nonpositive value the ray is empty. The parameter derivative
below will be taken about the strictly positive unit circle.
-/
namespace Theory.Droplet.Edge
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Set

def region (u : ℝ → ℝ) := {z : ℂ | ‖z‖ < √(u z.arg)}
def ink (u : ℝ → ℝ) : ℂ → ℝ := (region u).indicator 1

variable {u : ℝ → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem measurable (h : Continuous u) : MeasurableSet (region u) :=
  measurableSet_lt continuous_norm.measurable (h.sqrt.measurable.comp Complex.measurable_arg)

theorem bounded_radius (h : Continuous u) :
    ∃ R : ℝ, ∀ t ∈ Icc (-π) π, √(u t) ≤ R := by
  obtain ⟨R,a⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-π) π) h.sqrt.continuousOn
  exact ⟨R,fun t ht => le_trans (le_abs_self _) (a t ht)⟩

theorem ink_integrable (h : Continuous u) : Integrable (ink u) := by
  obtain ⟨R,b⟩ := bounded_radius h
  apply IntegrableOn.integrable_indicator _ (measurable h)
  refine (Flux.integrable_ball (continuous_const (y := (1:ℝ))) 0 R).mono_set ?_
  intro z hz
  rw [Metric.mem_ball,dist_zero_right]
  exact lt_of_lt_of_le hz (b _ ⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩)

theorem membership (u : ℝ → ℝ) {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (-π) π) :
    Complex.polarCoord.symm (r,t) ∈ region u ↔ r < √(u t) := by
  have a : (Complex.polarCoord.symm (r,t)).arg = t := by
    rw [Complex.polarCoord_symm_apply]
    simp only [Complex.ofReal_cos,Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨ht.1,ht.2.le⟩
  change ‖Complex.polarCoord.symm (r,t)‖ < √(u _) ↔ _
  rw [Complex.norm_polarCoord_symm,a,abs_of_pos hr]

def radial (f : ℂ → E) (p : ℝ × ℝ) := p.1 • f (Complex.polarCoord.symm p)

theorem radial_continuous {f : ℂ → E} (c : Continuous f) : Continuous (radial f) := by
  unfold radial
  simp_rw [Complex.polarCoord_symm_apply]
  exact continuous_fst.smul (c.comp (by fun_prop))

theorem radial_integrable (h : Continuous u) {f : ℂ → E} (c : Continuous f) :
    IntegrableOn (radial ((region u).indicator f))
      (Ioi (0:ℝ) ×ˢ Ioo (-π) π) (volume.prod volume) := by
  let A := Complex.polarCoord.symm ⁻¹' region u
  have a : MeasurableSet A := (measurable h).preimage (show Continuous
    (fun p => Complex.polarCoord.symm p) by simp_rw [Complex.polarCoord_symm_apply]; fun_prop).measurable
  have e : radial ((region u).indicator f) = A.indicator (radial f) := by
    funext p
    unfold radial
    by_cases b : Complex.polarCoord.symm p ∈ region u
    · rw [indicator_of_mem b,indicator_of_mem (show p ∈ A from b)]
    rw [indicator_of_notMem b,indicator_of_notMem (show p ∉ A from b),smul_zero]
  rw [e,integrableOn_indicator_iff a.nullMeasurableSet]
  obtain ⟨R,b⟩ := bounded_radius h
  refine ((radial_continuous c).continuousOn.integrableOn_compact
    ((isCompact_Icc (a := (0:ℝ)) (b := R)).prod (isCompact_Icc (a := -π) (b := π)))).mono_set ?_
  rintro ⟨r,t⟩ ⟨m,v,w⟩
  have d := Ioo_subset_Icc_self w
  exact ⟨⟨le_of_lt v,((membership u v w).mp m).le.trans (b t d)⟩,d⟩

theorem rays (h : Continuous u) {f : ℂ → E} (c : Continuous f) :
    (∫ z, ink u z • f z) =
      ∫ t in (-π)..π, ∫ r in (0:ℝ)..√(u t), r • f (Complex.polarCoord.symm (r,t)) := by
  have e (z : ℂ) : ink u z • f z = (region u).indicator f z := by
    by_cases b : z ∈ region u <;> simp [b,ink]
  have a := radial_integrable h c
  rw [IntegrableOn,← Measure.prod_restrict] at a
  unfold radial at a
  rw [funext e,← Complex.integral_comp_polarCoord_symm,polarCoord_target,
    Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ a,
    intervalIntegral.integral_of_le (by linarith [pi_pos]),integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [intervalIntegral.integral_of_le (sqrt_nonneg _),integral_Ioc_eq_integral_Ioo,
    show Ioo (0:ℝ) (√(u t)) = Ioi 0 ∩ Iio (√(u t)) by rfl,← setIntegral_indicator measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  by_cases b : r < √(u t)
  · rw [indicator_of_mem ((membership u hr ht).mpr b),indicator_of_mem (show r ∈ Iio _ from b)]
  rw [indicator_of_notMem (mt (membership u hr ht).mp b),smul_zero,
    indicator_of_notMem (show r ∉ Iio _ from b)]

end
end Theory.Droplet.Edge
