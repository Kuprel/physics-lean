import math.SlabMoments

/-!
# Continuum scalar correlations in two independent complex time gaps

A packet can contain any finite product of signed Schwartz smearings.
The middle packet occupies [0,d]. Reflect the first packet to the left
of time zero, and move the last packet to the right of time d. Leave
independent Euclidean gaps s and r on either side. The resulting
continuum moment has one joint continuation on both lower half-planes.
-/
namespace Theory.ThreePackets
open BulkSymmetry BulkState BulkDistribution Finset
open FieldProducts (Packet)
open BulkPackets (clock)
open PlaneReflection (reflect)
open ForwardShift (tick)

open Filter Topology
noncomputable section
variable {t d : ℝ}

def Fits (m : Packet) (d : ℝ) : Prop :=
  ∀ i z, m.f i z ≠ 0 → 0 ≤ z.1 ∧ z.1 ≤ d

theorem fits (m : Packet) : ∃ d : ℝ, 0 < d ∧ Fits m d := by
  choose C p using m.slab
  let b := univ.sup C
  refine ⟨(b:ℝ)+1,by positivity,fun i z h => ?_⟩
  have u : (C i : ℝ) ≤ b := by exact_mod_cast (le_sup (f := C) (mem_univ i))
  exact ⟨(p i z h).1,(p i z h).2.trans (u.trans (le_add_of_nonneg_right zero_le_one))⟩

def shift (s : ℝ) := BulkTransport.translate (s,0)

def reverse (m : Packet) (h : Fits m d) : Packet where
  length := m.length
  f i := shift d (reflect (m.f i))
  slab i := by
    refine ⟨⌈d⌉₊,fun z a => ?_⟩
    have b := h i (d-z.1,z.2) (by
      change m.f i (-(z.1-d),z.2-0) ≠ 0 at a
      simpa only [neg_sub,sub_zero] using a)
    change 0 ≤ d-z.1 ∧ d-z.1 ≤ d at b
    exact ⟨by linarith only [b],(sub_nonneg.mp b.1).trans (Nat.le_ceil d)⟩

theorem twice (f : Test) (d : ℝ) : shift d (reflect (shift d (reflect f))) = f := by
  ext z
  change f (-(-(z.1-d)-d),z.2-0-0) = f z
  rw [show -(-(z.1-d)-d) = z.1 by ring,sub_zero,sub_zero]

theorem compose (s r : ℝ) (f : Test) : shift s (shift r f) = shift (s+r) f := by
  ext z
  change f (z-(s,0)-(r,0)) = f (z-(s+r,0))
  rw [sub_sub,show (s,0)+(r,0) = (s+r,(0:ℝ)) by simp]

end
end Theory.ThreePackets
