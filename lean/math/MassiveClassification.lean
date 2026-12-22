import math.MassiveExhaustion
import math.ParticleTransfer

/-!
# Classification on every positive-mass shell
-/

namespace Theory.MassiveClassification
open SpinFrame SpinPoincare Wigner FrameChange SharpMass
open LittleCyclic ParticleTransfer
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : SharpMass.Action H} {m : ℝ} {hm : 0 < m}

theorem at_spin (R : Realization U (restFrames hm) (ShellMeasure.massive hm))
    (n : ℕ) (T : R.F ≃ₗᵢ[ℂ] SpinPower.space n)
    (e : ∀ a x, T (R.D a x) = SpinPower.spin hm n a (T x)) :
    Equivalent (K := ParticleHilbert.MassiveSpace hm n) U (SpinIrrep.massiveModel hm n).U := by
  refine by_model (K := ↥(SpinPower.space n)) R (SpinIrrep.massiveModel hm n) T ?_
  intro a x
  exact e a x

end
end Theory.MassiveClassification
