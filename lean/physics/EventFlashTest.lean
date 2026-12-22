import math.EventFlashTest
import physics.EventNormalInference

/-!
# Combining a local quantum measurement with light from a single flash

Two aligned transition probabilities predict the difference of the
two limiting arrival frequencies. A complete usable table and just
the longer limiting gap give the distant optical peak. Neither
statement needs any of the energy inequalities or an input radius.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Filter Topology Orbital JacobiEvolution.Coupled

namespace Flash
variable {G : Exterior} (F : Flash G) {Q : Mat} {t d C D S : ℝ} {p : Snapshot}

theorem pair_test (o : Normal.Aligned Q)
    (a : Normal.zero (Full.sample (F.orbit.experiment Q) t) = Normal.common)
    (b : Normal.shift (Full.sample (F.orbit.experiment Q) t) = Normal.common) :
    1/F.shorter - 1/F.longer = √(1/486 : ℝ)/π ∧
    Normal.target (Full.sample (F.orbit.experiment Q) t) = Normal.reserve := by
  obtain ⟨k,_,e⟩ := Normal.exact_pair (Normal.law _ o t) a b
  rw [eq_div_iff pi_pos.ne',mul_comm,← split,F.separated.1,k]
  exact ⟨rfl,e⟩

end Flash
end
end Theory.EventGeometry.Spherical.Optics
