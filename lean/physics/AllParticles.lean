import math.AllParticles
import physics.MassiveClassification

/-!
# Wigner classification of positive-energy particles

For the Poincaré double cover in 3+1 dimensions, classify strongly
continuous irreducible unitary actions with nontrivial translations
and scalar momentum spectra in the closed future cone. The starting
Hilbert space has no assumed wavefunction model or internal dimension.
Spin and helicity are recorded in half units. The positive-radius
massless models also carry a sign for the full turn.
-/

namespace Theory.AllParticles
open MeasureTheory SpinFrame SpinPoincare Wigner FrameChange SharpMass
open LittleCyclic ParticleTransfer SpinIrrep ContinuousSpin
noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {U : SharpMass.Action H} {W : SharpMass.Action K}

theorem exhaustion [CompleteSpace H] (h : Eligible U) : ∃ l, Represents U l := by
  rcases MassiveClassification.reduction h with ⟨m,pos,n,e⟩|⟨R⟩
  · exact ⟨.massive m pos n,e⟩
  · exact light (Classical.choice R)

theorem eligible {l : Label} (e : Represents U l) : Eligible U := by
  cases l <;> unfold Represents at e
  · rename_i m hm n
    exact pullback e (eligible_model (K := SpinPower.space n) (ParticleSpectrum.massive hm n))
  · rename_i n
    exact pullback e (eligible_model (K := ℂ) (ParticleSpectrum.light n))
  · rename_i r h s
    exact pullback e (eligible_model (K := Fiber) (ParticleSpectrum.continuous_spin h s))

/-- Exactly one massive spin, signed helicity, or positive-radius continuous
spin label, up to unitary equivalence of the full Poincaré action. -/
theorem all_particles [CompleteSpace H] (U : SharpMass.Action H) :
    Eligible U ↔ ∃! l : Label, Represents U l := by
  constructor
  · intro h
    obtain ⟨l,e⟩ := exhaustion h
    exact ⟨l,e,fun t f => unique f e⟩
  · rintro ⟨_,e,_⟩
    exact eligible e
end
end Theory.AllParticles
