import math.EnergyTests
import math.ObserverSpectrum

/-!
# The energy origin of a filtered state

Suppose each generator has a lower bound. To locate it, it suffices to
be able to prepare a second copy of any state with no positive
interaction cost. The infimum argument also works with arbitrarily
small positive errors, without eigenvectors at the infimum.
-/
namespace Theory.WindowEnergy
noncomputable section
open Set MeasureTheory

variable {G : Type*} {spectrum : G → Set ℝ}

open LorentzSpectrum ObserverSpectrum

/-- Each window is compared once with an attainable energy, using the
same vacuum for all directions. Pairing concerns the energy spectrum
alone and is independent of the filtering procedure. -/
def windows (μ : Measure Four) (s : G → Set ℝ) (vac : ℝ)
    (gen : ℝ → ℝ → ℝ → ℝ → G) : Prop :=
  ∀ t v a b, 0 < t → v^2 + a^2 + b^2 < t^2 →
    ∀ K : Set Four, IsCompact K →
      ∃ x ∈ s (gen t v a b), x ≤ vac + ∫ p in K, observed t v a b p ∂μ
end
end Theory.WindowEnergy
