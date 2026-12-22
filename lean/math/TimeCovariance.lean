import math.TimeShift
import math.PlanePoincare
import math.WightmanCovariance

/-!
# Poincaré covariance of all words

Translations along two timelike axes span the plane. Conjugating the
time translations by a single nonzero boost therefore supplies every
spacetime translation. Continuity of the moments yields strong
continuity on any Hilbert realization of the word form.
-/
namespace Theory.TimeCovariance
open Function
open BulkDistribution (Test Plane)
open PlaneAction (boost)

open SchwartzMoves (move)
open Real
open WightmanDomain (Motion)
noncomputable section

theorem conjugate (a s : ℝ) (f : Test) :
    boost.pull (-a) (move (s,0) (boost.pull a f)) = move (boost.L a (s,0)) f := by
  ext x
  change f (boost.L a (boost.L (-a) x - (s,0))) = f (x-boost.L a (s,0))
  rw [map_sub,← boost.add,add_neg_cancel,boost.zero]

theorem move_add (x y : Plane) (f : Test) : move x (move y f) = move (x+y) f := by
  ext z
  change f (z-x-y) = f (z-(x+y))
  rw [sub_sub]

end
end Theory.TimeCovariance
