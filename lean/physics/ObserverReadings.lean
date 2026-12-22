import math.ObserverReadings
import physics.SectorLabels
import physics.SampleBounds
import physics.WindowEnergy

namespace Theory
noncomputable section
open Set MeasureTheory Axioms PremiseLinks

variable {G : Type*} {s : G → Set ℝ} {vac : ℝ}
  {prepared : ℝ → ℕ → ℝ → Prop} {samples : Set ℝ}

namespace ObserverReadings

theorem nonnegative (spectrumBound : A24 s) (copies : A25 s vac samples prepared) :
    EnergyFloor samples 0 := by
  exact copies.samples_nonnegative spectrumBound

/-- An explicit model with exact additive preparations in a single
half-line spectrum above a common vacuum. -/
theorem additive (vac : ℝ) (h : EnergyFloor samples 0) :
    A24 (fun _ : Unit => Ici vac) ∧
    A25 (fun _ : Unit => Ici vac) vac samples
      (fun x n e => e = vac + n * x) := by
  exact ⟨fun _ => bddBelow_Ici, A25.additive_iff.mpr h⟩

section Windows
open LorentzSpectrum ObserverSpectrum

variable {μ : Measure Four}

theorem positivity (spectrumBound : A24 s) (copies : A25 s vac (windows μ) prepared) :
    floorTest μ :=
  fun t v a b ht hv K hK => nonnegative spectrumBound copies _ ⟨t,v,a,b,ht,hv,K,hK,rfl⟩

theorem support [IsFiniteMeasureOnCompacts μ]
    (spectrumBound : A24 s) (copies : A25 s vac (windows μ) prepared) :
    ∀ᵐ p ∂μ, forward p :=
  ObserverSpectrum.support μ (positivity spectrumBound copies)

/-- Even with a common vacuum, all single-window trials can pass
while the repeatability experiment fails. -/
theorem single_insufficient :
    ∃ μ : Measure Four, ∃ S : ℝ → Set ℝ, A24 S ∧ (∀ t, 0 ∈ S t) ∧
      WindowEnergy.windows μ S 0 (fun t _ _ _ => t) ∧
      ∀ P, ¬ A25 S 0 (windows μ) P := by
  obtain ⟨μ,S,h,v,w,bad⟩ := WindowEnergy.negative
  exact ⟨μ,S,h,v,w,fun _ copies => bad (positivity h copies)⟩

/-- Assemble the packet data used for spin and statistics. The caller
supplies intensity, growth and boost measurements. The window condition
is furnished by the copy experiment. -/
def packets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasureOnCompacts μ] {a b : ℕ}
    (spectrumBound : A24 s) (copies : A25 s vac (windows μ) prepared)
    (growth : ∃ d : ℕ, Integrable (fun p => ((1 + SpectralBoost.energy p.1)^d)⁻¹) μ)
    (state : (Four → ℝ) → E)
    (intensity : ∀ f, Continuous f → HasCompactSupport f → ‖state f‖^2 = ∫ p, (f p)^2 ∂μ)
    (act : ℝ → E →ₗᵢ[ℝ] E)
    (boost : ∀ x : ℝ, 0 < x → ∀ f, Continuous f → HasCompactSupport f →
      state (f ∘ LorentzSpectrum.change x) = Real.sqrt (x^a/x^b) • act x (state f)) :
    Packets E a b where
  μ := μ
  floor := positivity spectrumBound copies
  tempered := growth
  state := state
  intensity := intensity
  act := act
  transform := boost
end Windows

section Particles
open SpinFrame SpinPoincare FutureSpectrum StrongUnitary ParticleEnergy AllParticles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (U : SharpMass.Action E) (h : ∀ x, Continuous fun g => U g x)

theorem particle_floor (spectrumBound : A24 s)
    (copies : A25 s vac (ObserverParticles.readings U h) prepared) :
    EnergyFloor (ObserverParticles.readings U h) 0 := nonnegative spectrumBound copies

variable [CompleteSpace E]

theorem spectrum (spectrumBound : A24 s)
    (copies : A25 s vac (ObserverParticles.readings U h) prepared) :
    ∀ x, (JointMomentum.law (translations U h) x).support ⊆ cone :=
  MeasuredFrames.spectrum U h (particle_floor U h spectrumBound copies)

theorem forbidden (spectrumBound : A24 s)
    (copies : A25 s vac (ObserverParticles.readings U h) prepared)
    {B : Set Four} (hB : MeasurableSet B) (out : Disjoint B cone) (x : E) :
    JointMomentum.P (translations U h) hB x = 0 :=
  ObserverParticles.forbidden U h (particle_floor U h spectrumBound copies) hB out x

theorem classification (spectrumBound : A24 s)
    (copies : A25 s vac (ObserverParticles.readings U h) prepared)
    (irr : ∀ S : Submodule ℂ E, IsClosed (S : Set E) →
      (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (nt : ∃ a x, U (MomentumSpectrum.translate a) x ≠ x) :
    ∃! l : Label, Represents U l ∧ ClassifiedFrames.Law U l :=
  SectorLabels.unique U h (particle_floor U h spectrumBound copies) irr nt

/-- Existence of a bounded-below copy model is equivalent to the support
condition. The reverse direction constructs a new additive model. -/
theorem spectrum_iff (vacuum : ℝ) :
    (∃ (spec : Unit → Set ℝ) (prep : ℝ → ℕ → ℝ → Prop), A24 spec ∧
      A25 spec vacuum (ObserverParticles.readings U h) prep) ↔
      ∀ x, (JointMomentum.law (translations U h) x).support ⊆ cone := by
  constructor
  · rintro ⟨_,_,bound,copies⟩
    exact spectrum U h bound copies
  · intro supported
    exact ⟨_,_,additive vacuum ((ObserverParticles.support U h).mpr supported)⟩

/-- The energy readings of one future observer suffice. Lorentz covariance
of the action carries their floor to every other observer, and the joint
spectrum lies in the forward cone. -/
theorem spectrum_of_observer {v : Four} (hv : Observer v) (spectrumBound : A24 s)
    (copies : A25 s vac (readingsAt U h v) prepared) :
    ∀ x, (JointMomentum.law (translations U h) x).support ⊆ cone :=
  (single_observer U h hv).mp ((floor_at U h v).mp (nonnegative spectrumBound copies))

/-- A copy model for the readings of one observer exists exactly when the
spectrum lies in the forward cone. The converse constructs the model. The
forward direction is not a definitional unfolding: Lorentz covariance
(`law_move` and `observer_boost`) carries this observer's floor to every
other observer. -/
theorem spectrum_of_observer_iff {v : Four} (hv : Observer v) (vacuum : ℝ) :
    (∃ (spec : Unit → Set ℝ) (prep : ℝ → ℕ → ℝ → Prop), A24 spec ∧
      A25 spec vacuum (readingsAt U h v) prep) ↔
      ∀ x, (JointMomentum.law (translations U h) x).support ⊆ cone := by
  constructor
  · rintro ⟨_,_,bound,copies⟩
    exact spectrum_of_observer U h hv bound copies
  · intro supported
    exact ⟨_,_,additive vacuum ((floor_at U h v).mpr ((single_observer U h hv).mpr supported))⟩

end Particles
end ObserverReadings
end
end Theory
