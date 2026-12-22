import math.EventCertifiedReading
import math.EventAreaExample

/-!
# One sufficient log-error budget for the two predictions

These constants are sufficient, not necessary. All hypotheses
apart from the actual error model involve the measured table and
its candidate solution, with no true time or orbital radius.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital JacobiEvolution.Coupled Set
open scoped Matrix.Norms.Operator

namespace Trial

structure Limits (T : Trial) : Prop where
  slope : 0.00056 ≤ T.U.mid
  separation : 0.000035 ≤ T.s
  gain : 1.4 ≤ T.r
  block : ‖T.data.1.A‖ ≤ 1.05
  rotation : ‖T.W‖ ≤ 0.15
  tide : ‖T.U.force‖ ≤ 0.03
  spin_residual : ‖Full.spinResidual T.data T.W‖ ≤ 0.00000000000001
  tide_residual : ‖Full.tideResidual T.data T.W T.U.force‖ ≤ 0.00000000000001

end Trial

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G)
    {u i v w j z : E}
include f in
theorem covers_record {W : Window} {c : Reading W} (k : c.Matches (P i)) :
    W.Covers (P i) := by
  obtain ⟨_,d⟩ := f.seen i
  exact (c.valid k d).2

end Fits
end
end Theory.EventGeometry.Spherical
