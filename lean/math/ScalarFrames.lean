import math.BulkRotation

/-!
# Reflection planes in arbitrary Euclidean frames

All polynomials use the actual interacting state. Transporting the tests
on both sides of the plane transports the full reflection pairing.
-/
namespace Theory.ScalarFrames
open Filter Topology Finset
open BulkDistribution (Plane Test)

open GreenLimit (Rotation)
open PlaneReflection (reflect FutureTest Poly)
open FieldProducts (Packet)

noncomputable section
variable {t : ℝ} (R : Rotation) (a : Plane)

def move (f : Test) := BulkTransport.translate a (FreeKernel.pull R f)

end
end Theory.ScalarFrames
