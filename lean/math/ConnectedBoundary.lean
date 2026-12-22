import math.MixedTree
import math.FieldProducts
import math.SmoothExcitation

/-!
# A connected fourth moment across the reflection plane

A smooth source on the positive half-plane and its reflection have
an overlap bounded below independently of weak coupling. Use the
mixed tree estimate before taking the joint limit. The resulting
connected amplitude persists on an interval of real relative times.
Only one common time translation of the three insertions is used.
-/
namespace Theory.ConnectedBoundary
open QuarticLattice BulkDistribution BulkState MixedTree
open PlaneReflection (reflect)
open SmoothExcitation (source slab)

open PolynomialComparison (X)
open BulkCorrelations (Sample)
open Filter Topology Finset
noncomputable section

theorem source_nn (z : Plane) : 0 ≤ source z := by
  rw [SmoothExcitation.profile]
  exact mul_nonneg SmoothProbe.bump.nonneg SmoothProbe.bump.nonneg

abbrev limit := SchwingerLimit.along QuarticTori.sizes

open FieldProducts ScalarTransfer
open scoped InnerProductSpace

def packet (k : ℕ) : Packet := ⟨k,fun _ => source,fun _ => slab⟩

end
end Theory.ConnectedBoundary
