import math.BeamNormalization
import physics.InvariantChannels

/-!
# Relativistic normalization in spatial momentum coordinates

The same state factors apply to packets on either energy shell and
to the products of final-state channels. With the plane-wave
normalization 2E(2π)³ the resolution of the identity has reciprocal
density. A translation to total momentum preserves spatial volume.
-/
namespace Theory.PacketScattering
noncomputable section
open Real Set Filter MeasureTheory Topology
open scoped InnerProductSpace FourierTransform
open Wigner ShellMeasure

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

end
end Theory.PacketScattering
