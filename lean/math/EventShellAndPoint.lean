import math.EventMeasuredShell
import math.EventDensityBoundary

/-!
# The same finite data constrain a shell and leave a point free

Take reports at the two ends of the shell and optionally add
a report in its middle. One alternative geometry reproduces
all of them at once and preserves the exact shell integral.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
noncomputable section
open Real Set Orbital Optics AxisSurvey.Span

open Filter Topology Perturb

variable {G : Exterior} {U : Factor G} {B : Flash G} {j : ℕ}

theorem remember_read {z : Evidence} (h : Reads U B j z) :
    ∃ L : List (Flash G), ∀ V : Factor G, V.Dominant → Keeps U V L j → Reads V B j z := by
  obtain ⟨A,C,w⟩ := h
  obtain ⟨L,a⟩ := capture (U:=U) (A:=A) (B:=B) (C:=C) (j:=j) (z:=z) w.2
  refine ⟨L,fun V d v => ⟨A,C,of_dominant d,a V (V.allows d) ?_⟩⟩
  intro i
  exact v _ (List.get_mem _ _) i.2.val (Nat.le_of_lt_succ i.2.isLt)

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
