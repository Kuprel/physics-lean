import FromAxioms.MassiveExhaustion
import FromAxioms.ParticleTransfer

/-!
# Classification on every positive-mass shell
-/

namespace FromAxioms.MassiveClassification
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
end FromAxioms.MassiveClassification
