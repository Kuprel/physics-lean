import math.MeasuredFrames
import math.ClassifiedFrames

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

theorem transport {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A : Lifted → V → V} {z : ℂ} (a : Outputs c g A z) (L : V ≃ₗᵢ[ℂ] V) :
    Outputs c g (fun u x => L (A u (L.symm x))) z := by
  obtain ⟨R,p,u,f,e⟩ := a
  refine ⟨R,p,u,f,?_⟩
  intro x y
  constructor
  · rintro ⟨v,hv,rfl⟩
    rcases (e (L.symm x) _).mp ⟨v,hv,rfl⟩ with eq | eq
    · exact .inl (congrArg L eq)
    · exact .inr ((congrArg L eq).trans (L.map_smul _ _))
  · rintro (rfl | rfl)
    · exact ⟨u,f,rfl⟩
    · obtain ⟨v,hv,eq⟩ := (e (L.symm x) _).mpr (.inr rfl)
      exact ⟨v,hv,(congrArg L eq).trans (L.map_smul _ _)⟩

section
include h r hg

theorem massless {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (D : Light →* Module.End ℂ V)
    (unit : ∀ a v, ‖D a v‖ = ‖v‖)
    (cont : ∀ v, ContinuousAt (fun t => D (SpinLittle.move 0 0 t) v) 0)
    (irr : ∀ S : Submodule ℂ V, (∀ a, ∀ x ∈ S, D a x ∈ S) → S = ⊥ ∨ S = ⊤) :
    Module.finrank ℂ V = 1 ∧ ∃ n : ℤ, (∀ a v, D a v = SpinWave.helicity n a 1 • v) ∧
      Outputs c g (fun u x => lightParticle n u x) ((-1:ℂ)^(-n)) := by
  obtain ⟨d,n,e⟩ := light_classification D unit cont irr
  exact ⟨d,n,e,MeasuredFrames.helicity h r hg n⟩

theorem massive_spin {m : ℝ} (hm : 0 < m) (n : ℕ) :
    Module.finrank ℂ (space n) = n+1 ∧
    (∀ (t : ℝ) (ψ : Shell m → space n) (x : Bits n),
      (SpinParticle.massive hm n ⟨0,SpinLift.rot t⟩ ψ (rest hm)).1 x =
        SpinWeights.phase (weight x) t * (ψ (rest hm)).1 x) ∧
    Outputs c g (fun u x => SpinParticle.massive hm n u x) ((-1:ℂ)^n) :=
  ⟨(rest_multiplet hm n).1,spin_projection hm n,MeasuredFrames.spin h r hg hm n⟩

theorem frames {m : ℝ} (hm : 0 < m) (n : ℕ) (k : ℤ)
    (M : Section (rest hm)) (N : Section lightRay) :
    (∃ U : MassiveSpace hm n ≃ₗᵢ[ℂ] MassiveSpace hm n,
      (∀ u f, ⇑(U (ParticleHilbert.massive hm n u (U.symm f))) =ᵐ[ShellMeasure.massive hm]
        formula (SpinPower.spin hm n) M u f) ∧
      Outputs c g (fun u x => U (ParticleHilbert.massive hm n u (U.symm x))) ((-1:ℂ)^n)) ∧
    (∃ U : LightSpace ≃ₗᵢ[ℂ] LightSpace,
      (∀ u f, ⇑(U (light k u (U.symm f))) =ᵐ[ShellMeasure.light]
        formula (SpinWave.helicity k) N u f) ∧
      Outputs c g (fun u x => U (light k u (U.symm x))) ((-1:ℂ)^(-k))) := by
  obtain ⟨p,q⟩ := hilbert h r hg hm n k
  obtain ⟨A,a⟩ := massive_equivalent hm n M
  obtain ⟨B,b⟩ := light_equivalent k N
  exact ⟨⟨A,a,transport (V := MassiveSpace hm n) (A := fun u x => ParticleHilbert.massive hm n u x) p A⟩,⟨B,b,transport (V := LightSpace) (A := fun u x => light k u x) q B⟩⟩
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
