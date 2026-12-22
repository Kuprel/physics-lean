import math.EventFlashGates
import physics.EventFlashForecast

/-!
# A prediction expressed entirely as quantum probabilities

An arrival selects the start of a new preparation. The next arrival
in that same direction selects the end of the comparison. No time
reading, angular size, flash radius or source phase enters the
predicted windows. The geodesic model specifies the triggering
events, not the light intensity or probability of detecting a flash.
-/
namespace Theory.EventGeometry.Spherical.Optics.Flash
noncomputable section
open Real Set Filter Topology Orbital JacobiEvolution.Coupled

variable {G : Exterior} {E : Type*} {P : E → Snapshot} {i j : E}
  {Q B : Mat} {t d : ℝ} (F : Flash G)

theorem quantum (f : Fits P G) (n : G.Dominant)
    (a : Forty.first.mid.Covers (P i)) (b : Forty.second.mid.Covers (P j))
    (o : Normal.Aligned Q)
    (c : Normal.Close (Normal.zero (Full.sample (F.orbit.experiment Q) t)))
    (e : Normal.Close (Normal.shift (Full.sample (F.orbit.experiment Q) t)))
    (h : d ∈ Icc 0 (2*π)) (v : Normal.Aligned B) : F.Predictions B d := by
  obtain ⟨l,r⟩ := (Normal.law F.orbit o t).tide_window c e
  exact F.gates (F.forecast f n a b o c e h) v l r

theorem quantum_from_tables (f : Fits P G) (n : G.Dominant)
    {l : Reading Forty.first.mid} {r : Reading Forty.second.mid}
    (a : l.Matches (P i)) (b : r.Matches (P j))
    (o : Normal.Aligned Q)
    (c : Normal.Close (Normal.zero (Full.sample (F.orbit.experiment Q) t)))
    (e : Normal.Close (Normal.shift (Full.sample (F.orbit.experiment Q) t)))
    (h : d ∈ Icc 0 (2*π)) (v : Normal.Aligned B) : F.Predictions B d :=
  F.quantum f n (f.covers_record a) (f.covers_record b) o c e h v

end
end Theory.EventGeometry.Spherical.Optics.Flash
