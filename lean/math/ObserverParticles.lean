import math.ParticleEnergy
import math.AllParticles
import math.PremiseLinks
import math.PartOnePremises
import math.SpectralBounds
import math.FiniteCounts

/-!
# Observer energy readings and particle labels

Measure energy relative to zero, for every future timelike observer.
the energy bound is imposed on normalized expectation values. Irreducibility and
nontrivial translations specify the sector to be classified.
-/
namespace Theory.ObserverParticles
open SpinFrame SpinPoincare MeasureTheory FutureSpectrum StrongUnitary
  ParticleEnergy AllParticles PremiseLinks PartOnePremises
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Time homogeneity for two-time propagators suffices for Stone's theorem. -/
theorem generator [CompleteSpace E] (g : ℝ → ℝ → E ≃ₗᵢ[ℂ] E)
    (zero : ∀ x, g 0 0 x = x) (comp : ∀ a b c, g b c * g a b = g a c)
    (s1 : TimeShift g) (cont : ∀ x, Continuous fun t => g 0 t x) :
    ∃! A : E →ₗ.[ℂ] E, IsSelfAdjoint A ∧
      (∀ x : A.domain, ∀ t, HasDerivAt (fun s => g 0 s x.val) (-Complex.I • g 0 t (A x)) t) ∧
      ∀ x t, x ∈ A.domain ↔ DifferentiableAt ℝ (fun s => g 0 s x) t := by
  refine Stone.stone ⟨g 0, zero, ?_, cont⟩
  intro s t x
  rw [group_law_of_TimeShift g comp s1]
  rfl

variable (U : SharpMass.Action E) (h : ∀ x, Continuous fun g => U g x)

def readings : Set ℝ :=
  {r | ∃ v, Observer v ∧ ∃ x : (Stone.generator (worldline U h v)).domain,
    x.val ≠ 0 ∧ r = (⟪x.val, Stone.generator (worldline U h v) x⟫_ℂ).re / ‖x.val‖ ^ 2}
end
end Theory.ObserverParticles

namespace Theory.ObserverParticles
open SpinFrame SpinPoincare MeasureTheory FutureSpectrum StrongUnitary
  ParticleEnergy AllParticles PremiseLinks PartOnePremises
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (U : SharpMass.Action E) (h : ∀ x, Continuous fun g => U g x)

theorem floor_iff : EnergyFloor (readings U h) 0 ↔ PositiveEnergy U h := by
  constructor
  · intro floor v hv x
    by_cases hx : x.val = 0
    · simp [hx]
    have pos : 0 < ‖x.val‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    simpa only [zero_mul] using (le_div_iff₀ pos).mp (floor _ ⟨v,hv,x,hx,rfl⟩)
  · rintro pos _ ⟨v,hv,x,_,rfl⟩
    exact div_nonneg (pos v hv x) (sq_nonneg _)

variable [CompleteSpace E]

theorem support : EnergyFloor (readings U h) 0 ↔
    ∀ x, (JointMomentum.law (translations U h) x).support ⊆ cone :=
  (floor_iff U h).trans (support_iff (translations U h)).symm

/-- The joint momentum measurement assigns the zero projection to
every measurable region outside the future cone. -/
theorem forbidden (s3 : EnergyFloor (readings U h) 0) {s : Set Four}
    (hs : MeasurableSet s) (out : Disjoint s cone) (x : E) :
    JointMomentum.P (translations U h) hs x = 0 := by
  let T := translations U h
  have z : JointMomentum.law T x s = 0 := by
    apply measure_mono_null (show s ⊆ coneᶜ from Set.disjoint_left.mp out)
    exact ae_iff.mp ((cone_iff T).mpr ((floor_iff U h).mp s3) x)
  have eq := (JointMomentum.spectral T).2.2.2.2.1 hs x
  rw [measureReal_def, z, ENNReal.toReal_zero, sq_eq_zero_iff, norm_eq_zero] at eq
  exact eq

theorem lifts (ρ : Ordinary →* PU E) (c : Continuous ρ) :
    ∃ f : Lifted →* Unitaries E, (∀ g, (quotient E).π (f g) = ρ (projection g)) ∧
      ∃ hf : ∀ x, Continuous fun g => action f g x,
        EnergyFloor (readings (action f) hf) 0 ↔
          ∀ x, (JointMomentum.law (translations (action f) hf) x).support ⊆ cone := by
  obtain ⟨f,p,hf,e⟩ := projective ρ c
  exact ⟨f,p,hf,(floor_iff _ hf).trans e⟩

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
