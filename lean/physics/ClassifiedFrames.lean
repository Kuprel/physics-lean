import math.ClassifiedFrames
import physics.AllParticles

/-!
# Reading the classification in arbitrary measurable frames

For each of the three labels, every Borel choice of frames gives the
wavefunction law of the classified action through a fixed unitary map.
-/

namespace Theory.ClassifiedFrames
open MeasureTheory SpinFrame SpinPoincare Wigner FrameChange SharpMass
open ParticleTransfer SpinIrrep ContinuousSpin AllParticles
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : SharpMass.Action H}

theorem classification [CompleteSpace H] (h : Eligible U) :
    ∃! l, Represents U l ∧ Law U l := by
  obtain ⟨l,e,u⟩ := (all_particles U).mp h
  exact ⟨l,⟨e,law e⟩,fun t f => u t f.1⟩

end
end Theory.ClassifiedFrames
