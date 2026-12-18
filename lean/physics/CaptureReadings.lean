import math.CaptureReadings
import physics.ExperimentalConditions
import physics.EntropyReadings

namespace Theory
noncomputable section
open Real MeasureTheory Filter Topology Set ExperimentalConditions AreaCapacity EntropyReadings

namespace CaptureReadings

variable {G ℏ L κ A : ℝ} {R : Region}

/-- The comparison experiment can also be reconstructed from the heat law.
Thus the two conditions are alternatives for the same histories. -/
theorem heat_iff (hG : 0 < G) (hh : 0 < ℏ) :
    CaptureExperiment R G ℏ ↔ HeatLaw R G ℏ := by
  constructor
  · exact fun test => heat_of_gaps hG hh fun M p a m hm =>
      Response.iff_gaps.mp (test M p a m hm)
  · intro law M p a m hm
    apply (Response.iff_rate (p.smooth m hm).hasDerivAt).mpr
    have pos := hawking_pos hG hh hm.1
    apply le_of_mul_le_mul_left _ pos
    rw [mul_inv_cancel₀ pos.ne']
    exact law M p a m hm

theorem heat (hG : 0 < G) (hh : 0 < ℏ) (test : CaptureExperiment R G ℏ) :
    HeatLaw R G ℏ :=
  (heat_iff hG hh).mp test

theorem count (hG : 0 < G) (hh : 0 < ℏ) (cap : Capturable R G A)
    (test : CaptureExperiment R G ℏ) (W : ℕ) (read : R.reads W) :
    (W : ℝ) ≤ exp (A / (4 * (G * ℏ))) :=
  count_from_capture hG hh cap (heat hG hh test) W read

theorem capacity (hG : 0 < G) (hh : 0 < ℏ) (cap : Capturable R G A)
    (test : CaptureExperiment R G ℏ) :
    ∃ N : ℕ, IsGreatest {W | R.reads W} N ∧ (N : ℝ) ≤ exp (A / (4 * (G * ℏ))) :=
  finite_capacity R.one (count hG hh cap test)
end CaptureReadings
end
end Theory
