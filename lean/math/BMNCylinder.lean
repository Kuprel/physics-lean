import math.BMNGeometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrating on a finite time strip of the closed string
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Real Set MeasureTheory Filter Topology

abbrev Point := ℝ × ℝ
abbrev Profile := Point → ℝ

def strip := Icc (-1:ℝ) 1 ×ˢ Icc (-π) π
def measure : Measure Point := volume.restrict strip

theorem finite {f : Profile} (h : Continuous f) : Integrable f measure := by
  change IntegrableOn f (Icc (-1:ℝ) 1 ×ˢ Icc (-π) π)
  rw [Icc_prod_Icc]
  exact h.integrableOn_Icc

theorem positive {f : Profile} (hf : Continuous f) (hn : ∀ p, 0 ≤ f p)
    (h : 0 < f (0,0)) : 0 < ∫ p, f p ∂measure := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae (s := strip) (μ := volume)
    (show 0 ≤ᵐ[measure] f from Eventually.of_forall hn) (finite hf)).2 ?_
  apply Measure.measure_pos_of_mem_nhds volume (x := ((0:ℝ),(0:ℝ)))
  have a : Function.support f ∈ 𝓝 ((0:ℝ),(0:ℝ)) :=
    (isOpen_ne_fun hf continuous_const).mem_nhds h.ne'
  have b : strip ∈ 𝓝 ((0:ℝ),(0:ℝ)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds (by norm_num) (by norm_num))
      (Icc_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos)
  exact inter_mem a b

theorem time_first {f : Profile} (h : Continuous f) :
    (∫ p, f p ∂measure) =
      ∫ σ in Icc (-π) π, ∫ t in Icc (-1:ℝ) 1, f (t,σ) := by
  have i := finite h
  unfold measure strip at *
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at i ⊢
  exact integral_prod_symm f i

theorem space_first {f : Profile} (h : Continuous f) :
    (∫ p, f p ∂measure) =
      ∫ t in Icc (-1:ℝ) 1, ∫ σ in Icc (-π) π, f (t,σ) := by
  have i := finite h
  unfold measure strip at *
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at i ⊢
  exact integral_prod f i

theorem parts {u v du dv : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ x, HasDerivAt u (du x) x) (hv : ∀ x, HasDerivAt v (dv x) x)
    (cu : Continuous du) (cv : Continuous dv) (edge : u b * v b = u a * v a) :
    (∫ x in Icc a b, u x * dv x) = -(∫ x in Icc a b, du x * v x) := by
  have k := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ => hu x) (fun x _ => hv x)
    (cu.intervalIntegrable _ _) (cv.intervalIntegrable _ _)
  rw [edge,sub_self,zero_sub,intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab] at k
  rwa [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]

end
end Theory.PlaneWave
