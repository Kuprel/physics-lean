import FromAxioms.LeptonCM

/-!
# Closing the massive two-body phase space at threshold

Use the same energy windows on both sides of threshold. The radial
volume is O(R³), and R² is at most of order the window width at
threshold. This proves zero weight even at the endpoint.
-/
namespace FromAxioms.LeptonScattering
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open FormFactor (G g clifford square)
open Finset
open Optical Real Set Filter Topology MeasureTheory

variable {m E : ℝ}

theorem volume_estimate (hm : 0 < m) (W : ℝ) :
    0 ≤ cumulative m W ∧
    cumulative m W ≤ radius m W * (radius m W)^2 / (4*m^2*π) := by
  have hr : 0 ≤ radius m W := sqrt_nonneg _
  rw [angular]
  constructor
  · apply div_nonneg _ pi_pos.le
    apply intervalIntegral.integral_nonneg hr
    intro r _
    unfold radial
    positivity
  · have hi := intervalIntegral.integral_mono_on (μ := volume) hr
      ((radial_cont hm).intervalIntegrable _ _)
      (intervalIntegrable_const (c := (radius m W)^2/(4*m^2))) (by
        intro r h
        unfold radial
        exact div_le_div₀ (by positivity) (by nlinarith [h.1,h.2])
          (by positivity) (by nlinarith [sq_nonneg r]))
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
    refine (div_le_div_of_nonneg_right hi pi_pos.le).trans_eq ?_
    ring

theorem threshold (hm : 0 < m) (hE : 0 ≤ E) (h : E ≤ 2*m) :
    Tendsto (phaseWindow m E) (𝓝[>] 0) (𝓝 0) := by
  have hr : radius m E = 0 := Real.sqrt_eq_zero_of_nonpos (by nlinarith)
  have hc : cumulative m E = 0 := by rw [angular,hr,intervalIntegral.integral_same,zero_div]
  let b := fun δ => radius m (E+δ) * (m+δ/4) / (4*m^2*π)
  have hb : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    have h₁ : Continuous b := by unfold b radius; fun_prop
    have h₂ : b 0 = 0 := by simp [b,hr]
    have ht := (h₁.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h₂] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [phaseWindow,hc,sub_zero]
    exact div_nonneg (volume_estimate hm _).1 (le_of_lt hδ)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hd : 0 < δ := hδ
    rw [phaseWindow,hc,sub_zero]
    have ha : (radius m (E+δ))^2 ≤ δ*(m+δ/4) := by
      rw [radius,Real.sq_sqrt']
      apply max_le
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) hd.le]
      · positivity
    refine (div_le_div_of_nonneg_right (volume_estimate hm _).2 hd.le).trans ?_
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (show 0 ≤ radius m (E+δ) from sqrt_nonneg _))
      (by positivity)) hd.le).trans_eq ?_
    unfold b
    field_simp


end
end FromAxioms.LeptonScattering
