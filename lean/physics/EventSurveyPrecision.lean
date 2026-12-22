import math.EventSurveyPrecision
import physics.EventAngularBands

/-!
# Sound interval propagation for an unknown spherical exterior

All intervals are stated in terms of clock data and a single optical
measurement. The interval rule can decline to certify a record. Whenever
it succeeds it encloses the result for every admissible fit meeting
these input intervals, even if their hidden radii and profiles differ.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Orbital Set Real

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G)
  {u i v w j z : E} {t r : Triple} {s : Band}

theorem forty_ppm
    (a : Forty.first.Covers (P u) (P i) (P v))
    (b : Forty.second.Covers (P w) (P j) (P z))
    (d : Forty.source.Holds (f.signal i)) :
    ∃ (axis : Sky) (α : ℝ), α ∈ Ioo (0:ℝ) (π/2) ∧ sin α^2 = f.signal j ∧
      (∀ y, f.sees j y ↔ cos α ≤ axis.dot y) ∧
      21.50 < degrees α ∧ degrees α < 22.94 := by
  obtain ⟨axis,α,p,q,m⟩ := f.observed j
  have c := f.predict_band a b d Forty.ready
  rw [← q] at c
  exact ⟨axis,α,p,q,m,Forty.degrees_bound p c⟩

end Fits
end
end Theory.EventGeometry.Spherical
