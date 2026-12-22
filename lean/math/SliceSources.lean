import math.SliceMotion
import math.SliceApprox
import math.PacketJoin

/-!
# Sharp sources in the positive-time space

We close the ordinary positive-time packets in the state seminorms
obtained by multiplying by a fixed observable. This closure is again
multiplicative and is preserved by the forward clocks.
-/
namespace Theory.SliceSources
open QuarticLattice BulkSymmetry
open ForwardShift (Clock tick)
open BulkPackets (clock Slab)

open BulkDistribution (Test)

open FieldProducts (Packet)

open scoped Fin.CommRing
noncomputable section

def empty : Packet := ⟨0,Fin.elim0,fun i => Fin.elim0 i⟩

def singleton {f : Test} (h : Slab f) : Packet := ⟨1,fun _ => f,fun _ => h⟩

end
end Theory.SliceSources
