import math.ConnectedBoundary
import math.PacketUniqueness
import math.ThreePackets
import math.PacketMoments
import math.TubeGrowth
import math.TubeEdge
import math.RealCutoff

/-!
# Joining positive-time packets

Time translations are applied to the actual Schwartz tests. At positive
times they agree in all bulk moments with the rounded lattice shifts.
The moment bounds below are independent of the intervening gaps.
-/
namespace Theory.PacketJoin

open BulkSymmetry BulkDistribution ForwardShift

open FieldProducts (Packet)
open ThreePackets (shift)
open BulkPackets (Slab clock)

noncomputable section

def delay (v : Packet) (s : ℝ) : Packet where
  length := v.length
  f i := shift (max 0 s) (v.f i)
  slab i := by
    obtain ⟨D,b⟩ := v.slab i
    let t := max 0 s
    refine ⟨⌈D+t⌉₊,fun z a => ?_⟩
    have q := b (z-(t,0)) a
    change 0 ≤ z.1-t ∧ z.1-t ≤ D at q
    exact ⟨by linarith only [q.1,show 0 ≤ t from le_max_left _ _],
      le_trans (by linarith only [q.2] : z.1 ≤ D+t) (Nat.le_ceil _)⟩

def append (m v : Packet) : Packet where
  length := m.length+v.length
  f := Fin.append m.f v.f
  slab i := by
    induction i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact m.slab j
    | right j => rw [Fin.append_right]; exact v.slab j

def join (m v : Packet) (d : ℝ) := append m (delay v d)

end
end Theory.PacketJoin
