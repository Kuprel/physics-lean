import Mathlib
import math.Irreducible

/-!
# A chiral wave with a nonzero tail

Split a smooth exterior test at zero frequency. Neither part needs to
be introduced by a source on the measurement interval. The jump in the
cut spectrum prevents the positive part from having compact support.
-/
namespace Theory.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

abbrev Test := 𝓢(ℝ, ℂ)

def spec (g : Test) : Test := 𝓕 g

def upper (g : Test) : ℝ → ℂ := (Ioi (0:ℝ)).indicator (spec g)
def lower (g : Test) : ℝ → ℂ := (Iic (0:ℝ)).indicator (spec g)
def wave (f : ℝ → ℂ) : ℝ → ℂ := 𝓕⁻ f

theorem upper_int (g : Test) : Integrable (upper g) :=
  (spec g).integrable.indicator measurableSet_Ioi

theorem lower_int (g : Test) : Integrable (lower g) :=
  (spec g).integrable.indicator measurableSet_Iic

theorem transform_cont {f : ℝ → ℂ} (h : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h

theorem wave_cont {f : ℝ → ℂ} (h : Integrable f) : Continuous (wave f) := by
  simp_rw [show wave f = (fun x => 𝓕 f (-x)) from funext (Real.fourierInv_eq_fourier_neg f)]
  exact (transform_cont h).comp continuous_neg

theorem split_wave (g : Test) (x : ℝ) :
    wave (upper g) x + wave (lower g) x = g x := by
  have hf : 𝓕⁻ (⇑(spec g)) x = g x := by
    rw [spec,← SchwartzMap.fourierInv_coe,fourierInv_fourier_eq]
  rw [← hf,wave,wave,Real.fourierInv_eq,Real.fourierInv_eq,Real.fourierInv_eq]
  have hi := (Real.fourierIntegral_convergent_iff (f := ⇑(spec g)) (-x)).mpr
    ((spec g).integrable (μ := volume))
  simp only [inner_neg_right,neg_neg] at hi
  simpa only [upper,lower,← integral_indicator measurableSet_Ioi,compl_Ioi,
    ← integral_indicator measurableSet_Iic,Set.indicator_smul] using
    integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hi

theorem tail (g : Test) (hg : spec g 0 ≠ 0) : ¬HasCompactSupport (wave (upper g)) := by
  intro hc
  have hi := upper_int g
  have hw : Integrable (wave (upper g)) := (wave_cont hi).integrable_of_hasCompactSupport hc
  have hk : Integrable (𝓕 (upper g)) := by
    simpa only [wave,Real.fourierInv_eq_fourier_neg,neg_neg] using
      (show Integrable (fun x => wave (upper g) (-x)) from hw.comp_neg)
  let F := 𝓕 (wave (upper g))
  have ht : Tendsto F (𝓝 0) (𝓝 (F 0)) := (transform_cont hw).continuousAt
  have hp : F =ᶠ[𝓝[>] 0] ⇑(spec g) := by
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have he : upper g =ᶠ[𝓝 ξ] ⇑(spec g) :=
      (isOpen_Ioi.eventually_mem hξ).mono fun _ h => indicator_of_mem h _
    exact (hi.fourier_fourierInv_eq hk ((spec g).continuous.continuousAt.congr he.symm)).trans
      he.eq_of_nhds
  have hn : F =ᶠ[𝓝[<] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have he : upper g =ᶠ[𝓝 ξ] fun _ => 0 :=
      (isOpen_Iio.eventually_mem hξ).mono fun _ h => indicator_of_notMem
        (notMem_Ioi.mpr (mem_Iio.mp h).le) _
    exact (hi.fourier_fourierInv_eq hk (continuousAt_const.congr he.symm)).trans he.eq_of_nhds
  have a := tendsto_nhds_unique ((ht.mono_left nhdsWithin_le_nhds).congr' hp)
    ((spec g).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have b := tendsto_nhds_unique ((ht.mono_left nhdsWithin_le_nhds).congr' hn) tendsto_const_nhds
  exact hg (a.symm.trans b)


end
end Theory.NullFermion
