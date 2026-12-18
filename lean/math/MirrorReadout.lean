import math.ParticleReadings

/-! # Matching ordinary mirrored helicities to calibrated double-cover waves -/
namespace Theory.MirrorReadout
noncomputable section
open RecordSignals FrameReadings Causality ParticleFrames SignalAccess
  RodCalibration Wigner Matrix SpinPoincare SpinFrame SpinPower SpinParticle
  SpinLittle SpinOrbit SpinWave ParticleReadings Helicity

variable {F X : Type*} {D : Experiment F X Space}

/-- An ordinary integer helicity has twice that label on the double cover. -/
def Matches {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (D : Experiment F X Space) (U : fullLittleGroup →* Module.End ℂ W)
    (v : W) (n : ℤ) : Prop :=
  Predicts D (fun u x => lightParticle (2*n) u x) 1 ∧
    ∀ t : ℝ, U (rotationM t) v =
      lightParticle (2*n) ⟨0,SpinLift.shear 0 0 * SpinLift.rot t⟩
        (fun _ => 1) lightRay • v
end
end Theory.MirrorReadout
