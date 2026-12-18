import math.FlightReadings
import math.EinsteinSheet
import math.FluxCalibration

/-!
# Gas counts after the initial focusing segment

Start the gas experiment at a cut c strictly before the first caustic.
Use the same geodesic and the same transported frame on both sides
of the cut. The preceding segment need not be filled with this gas.
-/
namespace Theory
noncomputable section
open Set MeasureTheory Filter Topology Real FlightReadings
  LightSheets Raychaudhuri MetricLightSheets RayTransport Rays EinsteinSheet
  GasLightSheet GasFlux
open Curvature (SmoothFn smoothD)
open scoped Matrix.Norms.Operator

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}
  {p : P → BoltzmannCollision.Four} {F : ℝ → P → ℝ}
  {a : Arc} {e : Extension a} {G ℏ c m : ℝ}

namespace GasReadings

def J (e : Extension a) (c t : ℝ) := (metricOptics e).J (c+t)
def V (e : Extension a) (c t : ℝ) := (metricOptics e).V (c+t)
def R (e : Extension a) (c t : ℝ) := (metricOptics e).R (c+t)

/-- Compare two finite occupation readings, using the surprisal at
the start of the step. -/
def increments (p : P → BoltzmannCollision.Four) (F : ℝ → P → ℝ)
    (ℏ t : ℝ) (q : P) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), (1 + |log (F t q)|) * |F (t+h) q - F t q| ≤
    h * (2 * π / ℏ * weight p q * F t q)
end GasReadings

namespace GasReadings

omit [MeasurableSpace P] in
theorem slow_reading {q : P} {t : ℝ}
    (d : DifferentiableAt ℝ (fun r => F r q) t) (read : increments p F ℏ t q) :
    (1 + |log (F t q)|) * |deriv (fun r => F r q) t| ≤ 2 * π / ℏ * weight p q * F t q := by
  apply le_of_tendsto (d.hasDerivAt.tendsto_slope_zero_right.abs.const_mul (1 + |log (F t q)|))
  filter_upwards [read,self_mem_nhdsWithin] with h bound hp
  have pos : 0 < h := hp
  rw [smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr pos),mul_left_comm,inv_mul_le_iff₀ pos]
  exact bound
end GasReadings
end
end Theory
