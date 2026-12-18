import math.WindowEnergy
import math.SectorLabels

/-!
# The observer energy floor from repeatable preparations

A single reading does not fix the position of the vacuum in a bounded
spectrum. Use preparations of unbounded multiplicity in one generator.
The one-sided error may grow in total, with arbitrarily small excess
per copy. No vacuum eigenvector or common lower bound on different
generators is required.
-/
namespace Theory
noncomputable section
open Set MeasureTheory PremiseLinks

variable {G : Type*} {s : G → Set ℝ} {vac : ℝ}
  {prepared : ℝ → ℕ → ℝ → Prop} {samples : Set ℝ}

namespace ObserverReadings

section Windows
open LorentzSpectrum ObserverSpectrum

def windows (μ : Measure Four) : Set ℝ :=
  {x | ∃ t v a b : ℝ, 0 < t ∧ v^2 + a^2 + b^2 < t^2 ∧
    ∃ K : Set Four, IsCompact K ∧ x = ∫ p in K, observed t v a b p ∂μ}
end Windows
end ObserverReadings
end
end Theory
