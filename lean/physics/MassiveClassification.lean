import math.MassiveClassification
import physics.MassiveExhaustion

/-!
# Classification on every positive-mass shell
-/

namespace Theory.MassiveClassification
open SpinFrame SpinPoincare Wigner FrameChange SharpMass
open LittleCyclic ParticleTransfer
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : SharpMass.Action H} {m : ℝ} {hm : 0 < m}

theorem massive (R : Realization U (restFrames hm) (ShellMeasure.massive hm)) :
    ∃ n, Equivalent (K := ParticleHilbert.MassiveSpace hm n) U (SpinIrrep.massiveModel hm n).U := by
  obtain ⟨n,T,e⟩ := MassiveExhaustion.classify (H := R.F) (hm := hm) (V := R.D)
    (fun x => R.strong x) R.irreducible
  exact ⟨n,at_spin R n T e⟩

theorem reduction [CompleteSpace H] (h : Eligible U) :
    (∃ (m : ℝ) (hm : 0 < m) (n : ℕ), Equivalent (K := ParticleHilbert.MassiveSpace hm n) U (SpinIrrep.massiveModel hm n).U) ∨
      Nonempty (Realization U lightFrames ShellMeasure.light) := by
  rcases induction_theorem h with ⟨t,pos,⟨R⟩⟩|light
  · exact .inl ⟨t,pos,massive R⟩
  · exact .inr light

end
end Theory.MassiveClassification
