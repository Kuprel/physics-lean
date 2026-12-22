import math.EventFiniteErrors
import math.EventFiniteForecast
import math.EventHaloSurvey
import math.EventFiniteLimit

/-!
# The three-station forecast with independent logarithmic errors

Use all twelve raw readings only through the stated intervals.
The user of the implication must establish the log error budget
and the input tests. No distribution of errors is assumed.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Example
noncomputable section
open Real Set Orbital Optics

open Errors

def report (t : Reading) {G : Exterior} (U : Factor G) (F : Flash G) (m : Mark) (e : ℝ) :=
  ∃ p : Pairs, Recorded p U F 0 ∧ close (p 0) m.1 e ∧ close (p t.j) m.2 e

theorem recovers {G : Exterior} {U : Factor G} {F : Flash G} {m : Mark} {e : ℝ} {t : Reading}
    (h : report t U F m e) (u : Errors.encloses t m.1 m.2 e) : t.seen U F := by
  obtain ⟨p,k,c,d⟩ := h
  exact valid k c d u

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Example
