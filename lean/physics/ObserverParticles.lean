import math.ObserverParticles
import physics.AllParticles

namespace Theory.ObserverParticles
open SpinFrame SpinPoincare MeasureTheory FutureSpectrum StrongUnitary
  ParticleEnergy AllParticles PremiseLinks PartOnePremises
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (U : SharpMass.Action E) (h : ∀ x, Continuous fun g => U g x)

variable [CompleteSpace E]

theorem classification
    (irr : ∀ S : Submodule ℂ E, IsClosed (S : Set E) →
      (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (nt : ∃ a x, U (MomentumSpectrum.translate a) x ≠ x) :
    EnergyFloor (readings U h) 0 ↔ ∃! l : Label, Represents U l :=
  (floor_iff U h).trans ((ParticleEnergy.eligible U h irr nt).symm.trans (all_particles U))

theorem family {l : Label} (p : Represents U l) :
    EnergyFloor (readings U h) 0 :=
  (floor_iff U h).mpr ((condition U h).mpr (AllParticles.eligible p).positive)
end
end Theory.ObserverParticles
