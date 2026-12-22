import math.SectorLabels
import physics.ClassifiedFrames
import physics.MeasuredFrames

/-!
# Spin labels and changes of momentum frames

Use the character obtained at the fixed ray for the action on a
wavefunction. A measurable change of the reference frames conjugates
the two possible operators for a calibrated observer by the same unitary.
-/
namespace Theory.SectorLabels
open SpinFrame SpinPoincare Causality Wigner ParticleFrames SignalAccess RodCalibration
  SpinLittle SpinOrbit SpinParticle SpinPower SpinWave MeasuredFrames FrameChange
  ParticleHilbert PremiseLinks AllParticles ObserverParticles
noncomputable section
variable {c : ℝ} {G : Subgroup (Equiv.Perm Event)} {send : Event → Event → Prop}
  (h : Signals c G send) (r : Rods G) {g : Equiv.Perm Event} (hg : g ∈ G)

section
include h r hg

theorem massive_spin {m : ℝ} (hm : 0 < m) (n : ℕ) :
    Module.finrank ℂ (space n) = n+1 ∧
    (∀ (t : ℝ) (ψ : Shell m → space n) (x : Bits n),
      (SpinParticle.massive hm n ⟨0,SpinLift.rot t⟩ ψ (rest hm)).1 x =
        SpinWeights.phase (weight x) t * (ψ (rest hm)).1 x) ∧
    Outputs c g (fun u x => SpinParticle.massive hm n u x) ((-1:ℂ)^n) :=
  ⟨(rest_multiplet hm n).1,spin_projection hm n,MeasuredFrames.spin h r hg hm n⟩

end
end
end Theory.SectorLabels

namespace Theory.SectorLabels
open SpinFrame SpinPoincare Causality Wigner ParticleFrames SignalAccess RodCalibration
  SpinLittle SpinOrbit SpinParticle SpinPower SpinWave MeasuredFrames FrameChange
  ParticleHilbert PremiseLinks AllParticles ObserverParticles
noncomputable section
variable {c : ℝ} {G : Subgroup (Equiv.Perm Event)} {send : Event → Event → Prop}
  (h : Signals c G send) (r : Rods G) {g : Equiv.Perm Event} (hg : g ∈ G)

theorem unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : SharpMass.Action E) (cont : ∀ x, Continuous fun u => U u x)
    (s3 : EnergyFloor (readings U cont) 0)
    (irr : ∀ S : Submodule ℂ E, IsClosed (S : Set E) →
      (∀ u, ∀ x ∈ S, U u x ∈ S) → S = ⊥ ∨ S = ⊤)
    (nt : ∃ a x, U (MomentumSpectrum.translate a) x ≠ x) :
    ∃! l, Represents U l ∧ ClassifiedFrames.Law U l := by
  obtain ⟨l,e,u⟩ := classify U cont s3 irr nt
  exact ⟨l,⟨e,ClassifiedFrames.law e⟩,fun t f => u t f.1⟩
end
end Theory.SectorLabels
