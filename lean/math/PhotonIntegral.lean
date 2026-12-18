import math.PhotonChart

/-!
# Invariant integration in photon variables

The integration rule holds for vector-valued integrands. The inverse
energy weight cancels both the chart Jacobian and the change-of-frame
Jacobian, including for boosts. No choice of polarization is involved.
-/
namespace Theory.MaxwellReadings.PhotonCone
noncomputable section
open MeasureTheory Real Set Wigner LightMeasure SpinFrame SpinPoincare Matrix

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def weighted (f : Four → V) (v : Momentum) :=
  (energyOf 0 v)⁻¹ • f (LightMeasure.point v).momentum

theorem cancel_chart (f : Four → V) (x : Momentum) (h : x ∈ patch) :
    |(fderiv ℝ into x).det| • weighted f (into x) =
      (4*π) • f (cone (split x)) := by
  have pos : 0 < energyOf 0 (into x) := maps h
  rw [weighted,(jacobian h).2,shell h,smul_smul,mul_assoc,
    mul_inv_cancel₀ pos.ne',mul_one]

theorem spatial_integral (f : Four → V) :
    (∫ v in LightMeasure.domain, weighted f v) =
      (4*π) • ∫ p, f (cone p) ∂MaxwellPackets.μ := by
  rw [chart_measure,← setIntegral_congr_set cover,
    integral_image_eq_integral_abs_det_fderiv_smul volume patch_measurable
      (fun x h => (jacobian h).1.hasFDerivWithinAt) injective,
    ← normalized.setIntegral_preimage_emb split.measurableEmbedding,
    ← integral_smul]
  exact setIntegral_congr_fun patch_measurable (cancel_chart f)

theorem spatial_invariant (Λ : timeKeeping) (f : Four → V) :
    (∫ v in LightMeasure.domain, weighted (fun p => f (toMatrix Λ *ᵥ p)) v) =
      ∫ v in LightMeasure.domain, weighted f v := by
  have e := integral_image_eq_integral_abs_det_fderiv_smul volume LightMeasure.measurable
    (fun v h => (LightMeasure.jacobian Λ h).1.hasFDerivWithinAt)
    (LightMeasure.injective Λ) (weighted f)
  rw [LightMeasure.image] at e
  rw [e]
  apply setIntegral_congr_fun LightMeasure.measurable
  intro v hv
  have hp : 0 < energyOf 0 (flow Λ v) := LightMeasure.maps Λ hv
  simp only [weighted,(LightMeasure.jacobian Λ hv).2,moves Λ hv,smul_momentum,smul_smul]
  rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hp.ne',one_mul]

theorem invariant_frame (Λ : timeKeeping) (f : Four → V) :
    (∫ p, f (toMatrix Λ *ᵥ cone p) ∂MaxwellPackets.μ) = ∫ p, f (cone p) ∂MaxwellPackets.μ := by
  have e := spatial_invariant Λ f
  rw [spatial_integral,spatial_integral] at e
  have s := congrArg (fun x => (4*π)⁻¹ • x) e
  simp only [inv_smul_smul₀ (show 4*π ≠ 0 by positivity)] at s
  exact s

theorem invariant (g : Lifted) (f : Four → V) :
    (∫ p, f (frameMap g (cone p)) ∂MaxwellPackets.μ) = ∫ p, f (cone p) ∂MaxwellPackets.μ :=
  invariant_frame (project g.linear).1 f

end
end Theory.MaxwellReadings.PhotonCone
