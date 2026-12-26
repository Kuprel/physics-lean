import math.PlaneWard
import physics.BulkRotation
import physics.SliceMaps

/-!
# Ward identities for scalar distributions on the plane

Differentiate rotations or boosts directly on spacetime tests. The
ordinary interacting state satisfies the rotational identity. Conversely
the infinitesimal identity implies covariance for the entire flow.
-/
namespace Theory.PlaneWard
open BulkDistribution (Plane Test Φ)
open BulkState (state)
open SmearFourth (Weak)
open SliceSmooth (time space)
open PlaneAction
open Filter Topology Finset
noncomputable section
variable {k : ℕ} {t : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (ht : Weak t)

theorem prod_update [DecidableEq (Fin k)] (F : Fin k → Test) (i : Fin k) (f : Test) :
    (∏ j, Φ ht (Function.update F i f j)) =
      Φ ht f * ∏ j ∈ univ.erase i, Φ ht (F j) := by
  classical
  rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  congr 1
  exact prod_congr rfl fun j h => by rw [Function.update_of_ne (mem_erase.mp h).1]

def ordinary (ht : Weak t) (k : ℕ) : Form k ℝ where
  toFun F := state ht (∏ i, Φ ht (F i))
  cont := BulkDistribution.joint ht k
  map_update_add' := by
    intro _ F i f g
    rw [prod_update,prod_update,prod_update,map_add,add_mul,map_add]
  map_update_smul' := by
    intro _ F i c f
    rw [prod_update,prod_update,map_smul,smul_mul_assoc,map_smul]
    rfl

theorem euclidean (hs : 2*t ≤ UniformClustering.radius) (F : Fin k → Test) :
    variation rotation (ordinary ht k) F = 0 := by
  apply (equivalence rotation (ordinary ht k)).mp _ F
  intro f a
  exact BulkRotation.invariant ht hs univ f (turn a)

end
end Theory.PlaneWard
