import math.SpinAccess
import math.ObserverParticles

/-!
# What the two lifts of a measured frame do to the same wave

Only changes in the calibrated frame group are quantified over. After
fixing the orientation, the two operators compatible with the event
readings agree up to a single sign. For massive and massless wavefunctions
we compute that sign also in the completed Hilbert spaces.
-/
namespace Theory.MeasuredFrames
open SpinFrame SpinPoincare Causality Wigner Matrix ParticleFrames SignalAccess RodCalibration
  StrongUnitary SpinParticle SpinPower SpinWave ObserverParticles ParticleEnergy
  PremiseLinks AllParticles FutureSpectrum
noncomputable section

variable {c : ℝ} {G : Subgroup (Equiv.Perm Event)} {send : Event → Event → Prop}
  (h : Signals c G send) (r : Rods G)

def Fits (c : ℝ) (g : Equiv.Perm Event) (R : Frame) (v : Lifted) : Prop :=
  ∀ p, toCoords (stretch c (g p)) = event v (R *ᵥ toCoords (stretch c p))

def Outputs {V : Type*} [SMul ℂ V] (c : ℝ) (g : Equiv.Perm Event)
    (A : Lifted → V → V) (z : ℂ) : Prop :=
  ∃ R : Frame, (R = 1 ∨ R = Helicity.mirror) ∧
  ∃ u : Lifted, Fits c g R u ∧ ∀ x y, (∃ v, Fits c g R v ∧ A v x = y) ↔
    y = A u x ∨ y = z • A u x

include h r in
theorem outputs {V : Type*} [SMul ℂ V] {g : Equiv.Perm Event} (hg : g ∈ G)
    (A : Lifted → V → V) (z : ℂ) (hz : ∀ u x, A (other u) x = z • A u x) :
    Outputs c g A z := by
  obtain ⟨R,p,u,_,e⟩ := SpinAccess.readings h r hg
  refine ⟨R,p,u,(e u).mpr (.inl rfl),?_⟩
  intro x y
  constructor
  · rintro ⟨v,hv,rfl⟩
    rcases (e v).mp hv with rfl | rfl
    · exact .inl rfl
    · exact .inr (hz _ _)
  · rintro (rfl | rfl)
    · exact ⟨u,(e u).mpr (.inl rfl),rfl⟩
    · exact ⟨other u,(e _).mpr (.inr rfl),hz _ _⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

include h r in
theorem projective_action (ρ : Ordinary →* PU E) (cont : Continuous ρ) :
    ∃! f : Lifted →* Unitaries E, (∀ x, Continuous fun g => operator (f g) x) ∧
      (∀ g, (quotient E).π (f g) = ρ (projection g)) ∧
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        ∀ g ∈ G, Outputs c g (fun u x => operator (f u) x) s := by
  obtain ⟨f,⟨hf,eq⟩,unique⟩ := SpinorFrames.spin_lift ρ cont
  obtain ⟨s,hs,sgn⟩ := SpinorFrames.sign ρ f eq
  exact ⟨f,⟨hf,eq,s,hs,fun _ hg => outputs h r hg _ s sgn⟩,
    fun a ha => unique a ⟨ha.1,ha.2.1⟩⟩

theorem turn (u : Lifted) : other u = u * fullTurn := by
  rw [SpinorFrames.sheet,fullTurn,SpinLift.rot_two_pi]
  rfl

variable {g : Equiv.Perm Event} (hg : g ∈ G) {m : ℝ}
section
include h r hg

theorem spin (hm : 0 < m) (n : ℕ) :
    Outputs c g (fun u x => massive hm n u x) ((-1:ℂ)^n) := by
  apply outputs h r hg
  intro u x
  rw [turn,map_mul,Module.End.mul_apply,massive_sign,map_smul]

theorem helicity (n : ℤ) :
    Outputs c g (fun u x => lightParticle n u x) ((-1:ℂ)^(-n)) := by
  apply outputs h r hg
  intro u x
  rw [turn,map_mul,Module.End.mul_apply,massless_sign,map_smul]

theorem hilbert (hm : 0 < m) (n : ℕ) (k : ℤ) :
    Outputs c g (fun u x => ParticleHilbert.massive hm n u x) ((-1:ℂ)^n) ∧
    Outputs c g (fun u x => ParticleHilbert.light k u x) ((-1:ℂ)^(-k)) := by
  constructor
  · apply outputs h r hg
    intro u x
    rw [turn,map_mul]
    change ParticleHilbert.massive hm n u (ParticleHilbert.massive hm n fullTurn x) = _
    rw [ParticleHilbert.massive_turn,map_smul]
  · apply outputs h r hg
    intro u x
    rw [turn,map_mul]
    change ParticleHilbert.light k u (ParticleHilbert.light k fullTurn x) = _
    rw [ParticleHilbert.light_turn,map_smul]
end
end
end Theory.MeasuredFrames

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

theorem spectrum (s3 : EnergyFloor (readings U cont) 0) :
    ∀ x, (JointMomentum.law (translations U cont) x).support ⊆ cone :=
  (ObserverParticles.support U cont).mp s3

theorem classify (s3 : EnergyFloor (readings U cont) 0)
    (irr : ∀ S : Submodule ℂ E, IsClosed (S : Set E) →
      (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (nt : ∃ a x, U (MomentumSpectrum.translate a) x ≠ x) :
    ∃! l : Label, Represents U l :=
  (classification U cont irr nt).mp s3
end
end Theory.MeasuredFrames
