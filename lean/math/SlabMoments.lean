import math.SlabSpace
import math.SlabCutoff
import math.TwoTimeLimit

/-!
# Joint continuation through an unbounded time slab

The outer states are arbitrary field products. The middle observable
can be unbounded and have either sign. All three are taken from one
bulk state. The clipping heights go to infinity after the joint lattice
limit. The convergence proved here is in the open complex tube.
-/
namespace Theory.SlabMoments
open Filter Topology BulkSymmetry BulkState ForwardShift SlabSpace

open FieldProducts (Packet)
open TwoTimeLimit (height height_pos euclidean)

open BulkPackets (clock)

open scoped InnerProductSpace
noncomputable section

def compose (a b : Motion) : Motion where
  p n := (b.p n).trans (a.p n)
  iso n i j := (a.iso n _ _).trans (b.iso n i j)

end
end Theory.SlabMoments
