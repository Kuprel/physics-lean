import math.SchwingerPositive
import math.SchwingerCluster

/-!
# Vectors for joint positive-time tests

First realize finite sums of compact future products in the transfer
Hilbert space. The reflected norm is controlled by a weighted uniform
norm, so the same approximation that constructs the joint Schwinger
functions also converges in Hilbert norm.
-/
namespace Theory.SchwingerVectors
open Filter Topology Finset

open BulkDistribution (Plane Test)
open BulkPackets (Slab)
open PlaneReflection (θ reflect)
open FieldProducts (Packet)
open SchwingerGrowth (Points Joint tensor sample)
open SchwingerBlocks (Fits Reads pair W δ)
open SchwingerPositive (Future Forward norm_flip)
open SchwingerFunctions (value)
open scoped InnerProductSpace
noncomputable section
variable {k l : ℕ} {t : ℝ}

section
open SchwingerGrowth (majorant)
open PowerClustering (gauss)
open SchwingerBlocks (w_le wpos small dpos ρ)

theorem smaller {i j : ℕ} (h : i ≤ j) : δ j ≤ δ i := by
  unfold δ
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

end

end
end Theory.SchwingerVectors
