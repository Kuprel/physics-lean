import FromAxioms.BeamFlux

/-!
# Relativistic normalization in spatial momentum coordinates

The same state factors apply to packets on either energy shell and
to the products of final-state channels. With the plane-wave
normalization 2E(2π)³ the resolution of the identity has reciprocal
density. A translation to total momentum preserves spatial volume.
-/
namespace FromAxioms.PacketScattering
noncomputable section
open Real Set Filter MeasureTheory Topology
open scoped InnerProductSpace FourierTransform
open Wigner ShellMeasure

theorem reciprocal {E : ℝ} (h : 0 < E) : 2*E*(2*π)^3 * one E = 1 := by
  unfold one
  field_simp

theorem shell_weight {m : ℝ} (s : Set Spatial) {P : Spatial → Shell m} (hP : Measurable P)
    {f : Shell m → ENNReal} (hf : Measurable f) :
    (∫⁻ p, f p ∂(Optical.normalization • measure s P)) =
      ∫⁻ v in s, ENNReal.ofReal (one (energyOf m v)) * f (P v) := by
  rw [lintegral_smul_measure,formula s hP hf,smul_eq_mul,Optical.normalization,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro v
  rw [← mul_assoc,ShellMeasure.density,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold one
  ring

theorem product_norm (a b : Spatial → ℂ) {m n : ℝ}
    (ha : (∫ p, one (energyOf m p) * ‖a p‖^2) = 1)
    (hb : (∫ k, one (energyOf n k) * ‖b k‖^2) = 1) :
    (∫ p, ∫ P, (one (energyOf m p) * one (energyOf n (P-p))) *
      ‖a p * b (P-p)‖^2) = 1 := by
  have h (p : Spatial) :
      (∫ P, (one (energyOf m p) * one (energyOf n (P-p))) * ‖a p * b (P-p)‖^2) =
        one (energyOf m p) * ‖a p‖^2 := by
    have hr := integral_sub_right_eq_self (μ := volume)
      (fun k => one (energyOf n k) * ‖b k‖^2) p
    rw [hb] at hr
    calc
      _ = (one (energyOf m p) * ‖a p‖^2) *
          (∫ P, one (energyOf n (P-p)) * ‖b (P-p)‖^2) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with P
        rw [norm_mul,mul_pow]
        ring
      _ = _ := by rw [hr,mul_one]
  simpa only [h] using ha


end
end FromAxioms.PacketScattering
