import math.ChiralArrays

/-!
# Five readings of one chiral matter list

The pickup arrays see the two flat weak settings. Three dark-port
measurements separate pure colour, colour mixed with hypercharge, and
the gravitational trace. Only a neighbourhood of zero rotation is
used. Phase return is a separate calibration, needed to remove
finite-size rounding but not to establish the measure identity.
-/
namespace Theory
noncomputable section
open Filter Topology Charges AnomalyTraces ChiralMeasure PolarizationRates

namespace ArrayReadings

/-- The unrotated reference at the other port has amplitude one. -/
def dark (z : ℂ) : ℝ := TransitionMeter.click (z - 1)

theorem ref (z : ℂ) : dark z = 0 ↔ z = 1 := by
  have zero : TransitionMeter.click 0 = 0 := by simp [TransitionMeter.click]
  unfold dark
  rw [← zero,TransitionMeter.same]
  simp [sub_eq_zero]

/-- The rotation applied to each mode has angle θ divided by the
squared area. Compare the count at fixed θ as area increases. -/
def scan (R : Regulator) (D : ChiralRegulator.Background) (l : List Kind)
    (a b t : ℝ) : Prop :=
  ∀ᶠ θ : ℝ in 𝓝 0, Tendsto (fun n => dark (measure R D n a b 0 t θ l)) atTop (𝓝 0)
end ArrayReadings

open ArrayReadings

namespace ArrayReadings

variable {l : List Kind} {A B : ArrayProbe}

/-- An interval of small angles determines the generator without a
choice of logarithm or an assumption on any finite determinant. -/
theorem generator {q : ℝ} (h : ∀ᶠ θ : ℝ in 𝓝 0, rotation q θ = 1) : q = 0 := by
  have d : HasDerivAt (rotation q) (Complex.I * q) 0 := by
    unfold ChiralMeasure.rotation
    simpa using! ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (Complex.I * q)).cexp
  have z := d.unique ((hasDerivAt_const (0:ℝ) (1:ℂ)).congr_of_eventuallyEq h)
  simpa using (mul_eq_zero.mp z).resolve_left Complex.I_ne_zero

theorem coefficient {R : Regulator} {D : ChiralRegulator.Background} {a b t : ℝ}
    (h : scan R D l a b t) : anomaly l a b 0 t (ChiralRegulator.index D) = 0 := by
  apply generator
  filter_upwards [h] with θ test
  apply (ref _).mp
  have c : Continuous dark := TransitionMeter.continuous.comp (continuous_id.sub continuous_const)
  exact tendsto_nhds_unique (c.continuousAt.tendsto.comp (ChiralMeasure.limit R D a b 0 t θ l))
    test

/-- The traceless diagonal (a,b,-a-b) has only one pure cubic
coefficient. The weak pair makes no contribution to this coefficient. -/
theorem pure_colour (l : List Kind) (a b u : ℝ) :
    anomaly l a b u 0 0 = (a*b*(a+b)/2) * anomaly l 1 1 0 0 0 := by
  induction l with
  | nil => simp [anomaly]
  | cons k l ih =>
    have step : weights k (fun x => x^3 + 0*x) a b u 0 =
        (a*b*(a+b)/2) * weights k (fun x => x^3 + 0*x) 1 1 0 0 := by
      unfold weights
      split_ifs <;> ring
    simp only [anomaly,List.map_cons,List.sum_cons] at ih ⊢
    rw [step,ih]
    ring

theorem scan_of_cancel (h : Cancel l) (R : Regulator) (D : ChiralRegulator.Background)
    (a b t : ℝ) : scan R D l a b t := by
  apply Eventually.of_forall
  intro θ
  have c : Continuous dark := TransitionMeter.continuous.comp (continuous_id.sub continuous_const)
  have lim := (c.tendsto (rotation (anomaly l a b 0 t (ChiralRegulator.index D)) θ)).comp
    (ChiralMeasure.limit R D a b 0 t θ l)
  rw [h,show rotation 0 θ = 1 by simp [ChiralMeasure.rotation],(ref 1).mpr rfl] at lim
  exact lim
end ArrayReadings
end
end Theory
