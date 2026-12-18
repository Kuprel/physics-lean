import math.CaptureReadings
import physics.ExperimentalConditions
import physics.EntropyReadings

namespace Theory
noncomputable section
open Real MeasureTheory Filter Topology Set ExperimentalConditions AreaCapacity EntropyReadings

namespace CaptureReadings

variable {G ℏ L κ A : ℝ} {R : Region}

theorem heat (hG : 0 < G) (hh : 0 < ℏ) (test : CaptureExperiment R G ℏ) :
    HeatLaw R G ℏ :=
  heat_of_gaps hG hh fun M p a m hm => (test M p a m hm).gaps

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
