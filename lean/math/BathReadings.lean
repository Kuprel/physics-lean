import math.GasCalibration

/-!
# Freeze-out from finite reaction counts

The clock is the inverse temperature in units of the particle mass.
Calibrate the Hubble rate on the expanding radiation branch. Loading
uses equality of the two event counts, not a prescribed abundance.
Each forward event removes two particles and its reverse restores two.
-/
namespace Theory
noncomputable section
open Filter Topology Real PairFreezeOut

namespace BathReadings

def forward (Y : ℝ → ℝ) (r x : ℝ) := r * (Y x / x^3)^2
def backward (r b x : ℝ) := r * (b * exp (-x))^2

/-- Discrepancy between a short comoving count and its event prediction,
per unit change of inverse temperature. -/
def error (Y H : ℝ → ℝ) (r b x t : ℝ) :=
  t⁻¹ * (Y (x+t) - Y x) * (x * H x) -
    x^3 * (2 * backward r b x - 2 * forward Y r x)
/-- The dimensionless loading parameter is determined by the measured rates. -/
def tolerance (H : ℝ → ℝ) (s b r : ℝ) := 2 * r * (b * exp (-s)) / H s

theorem tolerance_iff {H : ℝ → ℝ} {s b r ε : ℝ} (h : 0 < H s) :
    tolerance H s b r ≤ ε ↔ 2 * r * (b * exp (-s)) ≤ ε * H s := div_le_iff₀ h

theorem tolerance_eq {H : ℝ → ℝ} {s b r h : ℝ} (hs : 0 < s) (hh : 0 < h)
    (e : H s * s^2 = h) :
    tolerance H s b r = (2*r/h) * equilibrium b s / s := by
  unfold tolerance equilibrium
  rw [show H s = h / s^2 from (eq_div_iff (by positivity)).mpr e]
  field_simp

end BathReadings
end
end Theory
