import math.MeasuredFrames
import physics.ObserverParticles

namespace Theory.MeasuredFrames
open SpinFrame SpinPoincare Causality Wigner Matrix ParticleFrames SignalAccess RodCalibration
  StrongUnitary SpinParticle SpinPower SpinWave ObserverParticles ParticleEnergy
  PremiseLinks AllParticles FutureSpectrum
noncomputable section

variable {c : ℝ} {G : Subgroup (Equiv.Perm Event)} {send : Event → Event → Prop}
  (h : Signals c G send) (r : Rods G)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {g : Equiv.Perm Event} (hg : g ∈ G) {m : ℝ}

variable [CompleteSpace E] (U : SharpMass.Action E) (cont : ∀ x, Continuous fun g => U g x)

theorem classify (s3 : EnergyFloor (readings U cont) 0)
    (irr : ∀ S : Submodule ℂ E, IsClosed (S : Set E) →
      (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (nt : ∃ a x, U (MomentumSpectrum.translate a) x ≠ x) :
    ∃! l : Label, Represents U l :=
  (classification U cont irr nt).mp s3
end
end Theory.MeasuredFrames
