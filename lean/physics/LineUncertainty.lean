import math.LineGaussians
import physics.CanonicalUnits

/-!
# Position and momentum variances in SI units

The scale in the closed momentum operator is the reduced Planck constant.
All analytic and equality statements are proved at arbitrary positive
scale in the mathematical layer.
-/
namespace Theory.CanonicalUnits
open Scales Line
noncomputable section

variable {f q p : Line.H}

/-- The determinant bound at physical momentum scale, including the
criterion for equality. -/
theorem line_uncertainty (h : FiniteMoments hbar_SI f q p) :
    hbar_SI^2/4 ≤ variance f q * variance f p - covariance f q p ^ 2 ∧
    (variance f q * variance f p - covariance f q p ^ 2 = hbar_SI^2/4 ↔ Gaussian f) :=
  h.uncertainty reduced_planck_pos

theorem line_spreads (h : FiniteMoments hbar_SI f q p) :
    hbar_SI/2 ≤ spread f q * spread f p ∧
    (spread f q * spread f p = hbar_SI/2 ↔ Gaussian f ∧ covariance f q p = 0) :=
  h.spread_uncertainty reduced_planck_pos

end
end Theory.CanonicalUnits
