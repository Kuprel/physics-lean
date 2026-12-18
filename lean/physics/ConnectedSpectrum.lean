import math.ConnectedSpectrum
import physics.LocalVacuumCyclicity

namespace Theory.ConnectedSpectrum
noncomputable section
open WightmanDomain GramCompletion TranslationAlgebra MeasureTheory Filter Topology SpinFrame
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H] (A : Action H)

/-- Apply repeatability directly to the spectral support in every
inertial time direction. -/
theorem support_of_copies {G : Type*} (s : G → Set ℝ) (bound : Axioms.A26 s)
    (vac : Observer → ℝ) {prep : Observer → ℝ → ℕ → ℝ → Prop}
    (copies : ∀ b : Observer, Axioms.A27 s (vac b)
      ((JointMomentum.data A).readings (FutureSpectrum.energy b.val)) (prep b)) (x : H) :
    (∀ᵐ p ∂JointMomentum.law A x, 0 ≤ p 0 ∧ Wigner.interval p ≤ 0) ∧
    (∀ᵐ t ∂IsolatedMass.masses (JointMomentum.law A x), 0 ≤ t) := by
  have hp := LocalVacuumCyclicity.spectrum_of_repeatability (JointMomentum.data A)
    (fun b : Observer => FutureSpectrum.energy b.val) bound copies
  have cone := (FutureSpectrum.cone_iff A).mpr (fun v hv =>
    (SpectralEnergy.halfspace A _).mpr (fun y => hp ⟨v,hv⟩ y)) x
  exact ⟨cone, IsolatedMass.support (cone.mono fun _ h => h.2)⟩
end
end Theory.ConnectedSpectrum
