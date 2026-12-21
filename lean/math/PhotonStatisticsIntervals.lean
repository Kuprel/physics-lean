import math.PhotonStatisticsCriterion
import math.SymmetricMomentsRectangle

/-!
# Exact classical feasibility for four independent intervals

All four instruments may specify asymmetric error bars. The minimizing
gains and the intensities need not be known in advance.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

variable {ν : Measure ℝ} {P : ℕ → ℝ} {n m a b : ℕ}
open SymmetricMoments
variable {X Y U V : ℝ}

theorem intervals (p : 0 < a) (q : a < b) (u : b < m) (I J K L : Band) :
    SymmetricMoments.compatible I J K L (possible m a b) ↔
      pass a b (I.quotient J) (K.quotient L) :=
  interval_test (by exact_mod_cast p) (by exact_mod_cast q) _ _ _ _ _
    (fun x y r s => criterion p q u x y r s)

end
end Theory.PhotonStatistics
