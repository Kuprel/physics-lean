import math.TimeResolved
import math.TimeCovariance
import math.TimeLocality
import math.OperatorDynamics
import math.SchwingerClock
import math.SchwingerSpatial

/-!
# Spatial translations on all sharp vectors

In the ordered Euclidean space the spatial flow moves all the tests
in a tensor. Time localization carries this identity over to sharp
vectors. Holomorphic uniqueness extends it to complex times.
-/
namespace Theory.TimeSpatial
open Filter Topology MeasureTheory

open BulkDistribution (Test Plane)
open BulkPackets (Slab)

open SchwingerSpatial (spatial)
open SectionDecay (Times Tests q)
open TimeLayers (positive)
open SignalLimit (focus)
open SharpAnalytic (tube)
open FiniteTube (axis)
open SchwartzMoves (move)
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ}
variable (r : ℝ)

def shift (F : Tests k) : Tests k := fun i => move (0,r) (F i)

theorem slide (F : Tests k) {s : Times k} {a : ℝ} (h : 0 < a) :
    shift r (focus s F a) = focus s (shift r F) a := by
  funext i
  ext z
  change focus s F a i (z-(0,r)) = _
  rw [focus,dite_eq_left h,SliceApprox.smooth_apply,focus,dite_eq_left h,SliceApprox.smooth_apply]
  simp only [Prod.fst_sub,sub_zero]
  rfl

theorem continuous : Continuous (shift (k := k) r) :=
  continuous_pi fun i => SchwartzMoves.joint.comp (f := fun F : Tests k => ((0,r),F i))
    (continuous_const.prodMk (continuous_apply i))

end
end Theory.TimeSpatial
