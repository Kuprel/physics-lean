import FromAxioms.WindowEnergy
import FromAxioms.SectorLabels

/-!
# The observer energy floor from repeatable preparations

A single reading does not fix the position of the vacuum in a bounded
spectrum. Use preparations of unbounded multiplicity in one generator.
The one-sided error may grow in total, with arbitrarily small excess
per copy. No vacuum eigenvector or common lower bound on different
generators is required.
-/
namespace FromAxioms
noncomputable section
open Set MeasureTheory SourceNode PremiseLinks

variable {G : Type*} {s : G → Set ℝ} {vac : ℝ}
  {prepared : ℝ → ℕ → ℝ → Prop} {samples : Set ℝ}

/-- The preparation relation records which total energies were attained
for n independent copies of a sample x. Fix the generator before choosing
the multiplicity and the accuracy. -/
def SourceNode.A22.repeatable (s : G → Set ℝ) (vac : ℝ) (samples : Set ℝ)
    (prepared : ℝ → ℕ → ℝ → Prop) : Prop :=
  ∀ x ∈ samples, ∃ g : G, ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, N ≤ n ∧ ∃ e ∈ s g, prepared x n e ∧ e ≤ vac + n * (x + ε)

namespace ObserverReadings

theorem nonnegative (a22 : A22 s) (copies : A22.repeatable s vac samples prepared) :
    EnergyFloor samples 0 := by
  intro x hx
  obtain ⟨g,hrep⟩ := copies x hx
  obtain ⟨L,hL⟩ := a22 g
  by_contra! neg
  have pos : 0 < -x / 2 := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((vac - L) / (-x / 2))
  obtain ⟨n,hn,e,he,_,le⟩ := hrep N _ pos
  have h : (vac - L) / (-x / 2) < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  linarith [(div_lt_iff₀ pos).mp h, show L ≤ e from hL he]

/-- An explicit model with exact additive preparations in a single
half-line spectrum above a common vacuum. -/
theorem additive (vac : ℝ) (h : EnergyFloor samples 0) :
    A22 (fun _ : Unit => Ici vac) ∧
    A22.repeatable (fun _ : Unit => Ici vac) vac samples
      (fun x n e => e = vac + n * x) := by
  refine ⟨fun _ => bddBelow_Ici, fun x hx => ⟨(),fun N ε hε =>
    ⟨N,le_rfl, vac + N * x,?_,rfl,?_⟩⟩⟩
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (h x hx))
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le)
      (by positivity)) _

section Windows
open LorentzSpectrum ObserverSpectrum

def windows (μ : Measure Four) : Set ℝ :=
  {x | ∃ t v a b : ℝ, 0 < t ∧ v^2 + a^2 + b^2 < t^2 ∧
    ∃ K : Set Four, IsCompact K ∧ x = ∫ p in K, observed t v a b p ∂μ}

variable {μ : Measure Four}

theorem positivity (a22 : A22 s) (copies : A22.repeatable s vac (windows μ) prepared) :
    floorTest μ :=
  fun t v a b ht hv K hK => nonnegative a22 copies _ ⟨t,v,a,b,ht,hv,K,hK,rfl⟩

theorem support [IsFiniteMeasureOnCompacts μ]
    (a22 : A22 s) (copies : A22.repeatable s vac (windows μ) prepared) :
    ∀ᵐ p ∂μ, forward p :=
  ObserverSpectrum.support μ (positivity a22 copies)

/-- Even with a common vacuum, all single-window trials can pass
while the repeatability experiment fails. -/
theorem single_insufficient :
    ∃ μ : Measure Four, ∃ S : ℝ → Set ℝ, A22 S ∧ (∀ t, 0 ∈ S t) ∧
      WindowEnergy.windows μ S 0 (fun t _ _ _ => t) ∧
      ∀ P, ¬ A22.repeatable S 0 (windows μ) P := by
  obtain ⟨μ,S,h,v,w,bad⟩ := WindowEnergy.negative
  exact ⟨μ,S,h,v,w,fun _ copies => bad (positivity h copies)⟩

/-- Assemble the packet data used for spin and statistics. The caller
supplies intensity, growth and boost measurements. The window condition
is furnished by the copy experiment. -/
def packets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasureOnCompacts μ] {a b : ℕ}
    (a22 : A22 s) (copies : A22.repeatable s vac (windows μ) prepared)
    (growth : ∃ d : ℕ, Integrable (fun p => ((1 + SpectralBoost.energy p.1)^d)⁻¹) μ)
    (state : (Four → ℝ) → E)
    (intensity : ∀ f, Continuous f → HasCompactSupport f → ‖state f‖^2 = ∫ p, (f p)^2 ∂μ)
    (act : ℝ → E →ₗᵢ[ℝ] E)
    (boost : ∀ x : ℝ, 0 < x → ∀ f, Continuous f → HasCompactSupport f →
      state (f ∘ LorentzSpectrum.change x) = Real.sqrt (x^a/x^b) • act x (state f)) :
    Packets E a b where
  μ := μ
  floor := positivity a22 copies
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

theorem particle_floor (a22 : A22 s)
    (copies : A22.repeatable s vac (ObserverParticles.readings U h) prepared) :
    EnergyFloor (ObserverParticles.readings U h) 0 := nonnegative a22 copies

variable [CompleteSpace E]

theorem spectrum (a22 : A22 s)
    (copies : A22.repeatable s vac (ObserverParticles.readings U h) prepared) :
    ∀ x, (JointMomentum.law (translations U h) x).support ⊆ cone :=
  MeasuredFrames.spectrum U h (particle_floor U h a22 copies)

theorem forbidden (a22 : A22 s)
    (copies : A22.repeatable s vac (ObserverParticles.readings U h) prepared)
    {B : Set Four} (hB : MeasurableSet B) (out : Disjoint B cone) (x : E) :
    JointMomentum.P (translations U h) hB x = 0 :=
  ObserverParticles.forbidden U h (particle_floor U h a22 copies) hB out x

theorem classification (a22 : A22 s)
    (copies : A22.repeatable s vac (ObserverParticles.readings U h) prepared)
    (irr : ∀ S : Submodule ℂ E, IsClosed (S : Set E) →
      (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (nt : ∃ a x, U (MomentumSpectrum.translate a) x ≠ x) :
    ∃! l : Label, Represents U l ∧ ClassifiedFrames.Law U l :=
  SectorLabels.unique U h (particle_floor U h a22 copies) irr nt

end Particles
end ObserverReadings
end
end FromAxioms
