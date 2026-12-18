import math.FrameDetector
import math.ProbeIntensities

/-!
# A neutral pair with two independent compositions

The static experiment already has two charge measurements. Suppose a
body contains Z proton-electron pairs and N neutrons, with additive
electric charge. The two measurements determine the charges of a
minimal family if the two compositions are linearly independent.
Neither the composition nor its relation to particle charges is
specified by the acceleration axioms.
-/
namespace Theory.ChiralExperiments
noncomputable section
open Charges ChargeTests StaticExperiments AnomalyTraces ChiralRegulator
  ModelOperations TransitionMeter

variable {P S : Type*} (T : StaticTest P S)

/-- The calibration uses particle counts, without any anomaly,
regulator or detector hypothesis. -/
def composition (q e : ℝ) (Z N : ℕ) := Z * hydrogen q e + N * neutron q

def samples (q e : ℝ) (Z N Z' N' : ℕ) : Prop :=
  T.sourceCharge T.pair = composition q e Z N ∧
  T.probeCharge T.pair = composition q e Z' N'

theorem charges {q e : ℝ} {Z N Z' N' : ℕ}
    (independent : Z * N' ≠ Z' * N) (cal : samples T q e Z N Z' N') :
    q = 2/3 ∧ e = -1 := by
  have det : (Z:ℝ) * N' - Z' * N ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast independent)
  have h := cal.1.symm.trans T.neutral.1
  have k := cal.2.symm.trans T.neutral.2
  unfold composition at h k
  have a : hydrogen q e = 0 := by
    apply (mul_eq_zero.mp (show ((Z:ℝ) * N' - Z' * N) * hydrogen q e = 0 from ?_)).resolve_left det
    linear_combination (N':ℝ) * h - (N:ℝ) * k
  have b : neutron q = 0 := by
    apply (mul_eq_zero.mp (show ((Z:ℝ) * N' - Z' * N) * neutron q = 0 from ?_)).resolve_left det
    linear_combination (Z:ℝ) * k - (Z':ℝ) * h
  unfold hydrogen proton down at a
  unfold neutron down at b
  constructor <;> linarith

variable (R : ChiralMeasure.Regulator) (B C : Background)
    {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Meter O)

/-- Repeating an identical multiplet any positive number of times
preserves and reflects cancellation, including the colour anomaly. -/
theorem cancel_copies {m : ℕ} (hm : 0 < m) (l : List Kind) :
    Cancel (copies m l) ↔ Cancel l := by
  simp only [Cancel,anomaly,copies,List.map_flatten,List.map_replicate,
    List.sum_flatten,List.sum_replicate,nsmul_eq_mul,mul_eq_zero,
    (Nat.cast_pos.mpr hm : (0:ℝ) < m).ne',false_or]

theorem measure_iff (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C)
    {m : ℕ} (hm : 0 < m) (q e : ℝ) :
    ChiralMeasure.consistent R B C (copies m (family q e)) ↔ q = 2/3 ∧ e = -1 := by
  rw [ChiralMeasure.criterion R B C _ (copies_allowed (allowed q e) m) hi,
    cancel_copies hm,family_cancel]

def flux (l : List Kind) : Prop := FluxPump.admits l 0 0 ∧ FluxPump.admits l 0 1

open PolarizationRates ProbeIntensities

theorem intensities {q e : ℝ} {Z N Z' N' : ℕ} {m : ℕ}
    (independent : Z * N' ≠ Z' * N) (cal : samples T q e Z N Z' N')
    (hm : 0 < m) (X Y : ArrayProbe)
    (x : Bounded X (copies m (family q e)) 0)
    (y : Bounded Y (copies m (family q e)) 1) :
    unchanged X (copies m (family q e)) 0 ∧ unchanged Y (copies m (family q e)) 1 :=
  (both_iff X Y hm q e x y).mpr (charges T independent cal)
end
end Theory.ChiralExperiments
