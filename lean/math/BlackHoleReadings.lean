import math.ScalarScaling
import math.KruskalReadings

/-!
# The regular scalar state in the two-exterior experiment

The lab here uses all compact smooth scalar sources on the extended
Schwarzschild spacetime. Its exterior is defined by support. Its
equations and time translations are fixed by the metric. The input is
a family of finite packet measurements, including local measurements
of the smooth remainder and the half-turn comparison of exterior modes.

The result concerns the free scalar packet model with this calibration.
It does not assert the existence of the input measurements for every
metric, or characterize all states by a wavefront set condition.
-/
namespace Theory
noncomputable section
open Filter Topology SchwarzschildPackets ScalarPatches
open KruskalRadius (region Plane)
open Unruh PremiseLinks GaussianReadings
open scoped Real InnerProductSpace ComplexOrder

namespace BlackHoleReadings

def lab {R : ℝ} (hR : 0 < R) (m : ℝ) (a : Levels) :
    KillingReadings.Lab Test (Test ⊕ NullTest) where
  level := a
  equation := SchwarzschildPackets.equation hR m
  outside := exterior
  shift := shift
end BlackHoleReadings

namespace BlackHoleReadings
variable {R m c b : ℝ} {hR : 0 < R} {a : Levels}

def path (R c b t : ℝ) := KruskalReadings.orbit R c b (surfaceGravity c R) t

theorem exterior_path (h : 0 < R) (hc : 0 < c) (hb : 0 < b) (t : ℝ) :
    path R c b t ∈ right := by
  have hn : 0 < KruskalReadings.radialScale R := Real.sqrt_pos.mpr (KruskalReadings.positive h)
  constructor
  · exact mul_neg_of_pos_of_neg (Real.exp_pos _)
      (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hn)
  exact mul_pos (Real.exp_pos _) (div_pos (by positivity) hn)

theorem separation (h : 0 < R) (hc : 0 < c) (hb : 0 < b) (t : ℝ) (ht : t ≠ 0) :
    ScalarScaling.interval R (path R c b 0) (path R c b t) < 0 := by
  change KruskalReadings.tangent R c b (surfaceGravity c R) t < 0
  rw [KruskalReadings.interval h hb]
  exact interval_neg c b _ 0 hc.ne' hb.ne'
    (mul_ne_zero (div_ne_zero (KruskalReadings.gravity h hc).ne' hb.ne') ht)

def reading (L : Lens R ScalarScaling.base) (c b ε t : ℝ) :=
  ScalarScaling.value L (path R c b 0) (path R c b t) ε

/-- The action on the packet centers is an isometry also when the
line element is computed using the ingoing Schwarzschild chart. -/
theorem measured_metric (h : 0 < R) (t : ℝ) {p : Plane} (hp : p ∈ region) (hv : p.2 ≠ 0)
    (X : Plane) (s θ φ : ℝ) :
    Schwarzschild.form (R/2) (KruskalRadius.radius R p) s
      ![(KruskalChart.velocity R p X).1, (KruskalChart.velocity R p X).2, θ, φ]
      ![(KruskalChart.velocity R p X).1, (KruskalChart.velocity R p X).2, θ, φ] =
    KruskalMetric.line R (boost t p) (boost t X) (θ^2 + s^2 * φ^2) := by
  rw [line_invariant,KruskalMetric.isometry h hp hv]

def period (R c : ℝ) := 2 * π * c / surfaceGravity c R
end BlackHoleReadings
end
end Theory
