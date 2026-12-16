import FromAxioms.SlabMoments

/-!
# Continuum scalar correlations in two independent complex time gaps

A packet can contain any finite product of signed Schwartz smearings.
The middle packet occupies [0,d]. Reflect the first packet to the left
of time zero, and move the last packet to the right of time d. Leave
independent Euclidean gaps s and r on either side. The resulting
continuum moment has one joint continuation on both lower half-planes.
-/
namespace FromAxioms.ThreePackets
open BulkSymmetry BulkState BulkDistribution Finset
open FieldProducts (Packet)
open BulkPackets (clock)
open PlaneReflection (reflect)
open ForwardShift (T tick)
open BulkTransport (Agree)
open SmearFourth (Weak)
open SlabMoments (Window)
open Filter Topology
noncomputable section
variable {t d : ℝ} (ht : Weak t)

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

theorem reverse_agree (m : Packet) (p : 0 < d) (h : Fits m d) :
    Agree ht (T ht (clock d) (Motion.act ht mirror (FieldProducts.obs ht (reverse m h))))
      (FieldProducts.obs ht m) := by
  have k := SlabCutoff.move ht (tick (clock d)) (FieldProducts.reflect_obs ht (reverse m h))
  have a (i : Fin m.length) :
      Agree ht (T ht (clock d) (Φ ht (reflect (shift d (reflect (m.f i)))))) (Φ ht (m.f i)) := by
    have b := BulkPackets.moved ht p (reflect (shift d (reflect (m.f i))))
    change Agree ht _ (Φ ht (shift d (reflect (shift d (reflect (m.f i)))))) at b
    rwa [twice] at b
  exact fun y => (k y).trans (FieldProducts.transport ht (tick (clock d)) univ
    (fun i => reflect (shift d (reflect (m.f i)))) m.f a y)

def window (m : Packet) (p : 0 < d) (h : Fits m d) : Window ht where
  duration := d
  pos := p
  f := FieldProducts.obs ht m
  g := FieldProducts.obs ht (reverse m h)
  start := SlabSpace.local_packet m
  finish := SlabSpace.local_packet (reverse m h)
  reverse := reverse_agree ht m p h

def left (u : Packet) (s : ℝ) := ∏ i, Φ ht (reflect (shift s (u.f i)))

theorem left_agree (u : Packet) {s : ℝ} (p : 0 < s) :
    Agree ht (Motion.act ht mirror (SlabSpace.translated (ht := ht) u s).val)
      (left ht u s) := by
  have a := SlabCutoff.move ht mirror (FieldProducts.shift_obs ht u p)
  exact fun y => (a y).trans (FieldProducts.transport ht mirror univ
    (fun i => shift s (u.f i)) _ (fun i => PlaneReflection.action ht (shift s (u.f i))) y)

theorem right_agree (v : Packet) {r : ℝ} (p : 0 < d) (q : 0 < r) :
    Agree ht (T ht (clock d) (SlabSpace.translated (ht := ht) v r).val)
      (FieldProducts.shifted ht v (d+r)) := by
  have a := SlabCutoff.move ht (tick (clock d)) (FieldProducts.shift_obs ht v q)
  have k (i : Fin v.length) : Agree ht (T ht (clock d) (Φ ht (shift r (v.f i))))
      (Φ ht (shift (d+r) (v.f i))) := by
    rw [← compose]; exact BulkPackets.moved ht p _
  exact fun y => (a y).trans (FieldProducts.transport ht (tick (clock d)) univ
    (fun i => shift r (v.f i)) (fun i => shift (d+r) (v.f i)) k y)

def moment (u m v : Packet) (d s r : ℝ) :=
  state ht (left ht u s * FieldProducts.obs ht m * FieldProducts.shifted ht v (d+r))

theorem match_time (u m v : Packet) (p : 0 < d) (h : Fits m d) {s r : ℝ}
    (a : 0 < s) (b : 0 < r) :
    SlabMoments.moment (window ht m p h) u v s r = (moment ht u m v d s r : ℂ) := by
  change (state ht (FieldProducts.obs ht m * (T ht (clock d) (SlabSpace.translated v r).val *
    Motion.act ht mirror (SlabSpace.translated u s).val)) : ℂ) = _
  rw [mul_left_comm,right_agree ht v p b,mul_comm (FieldProducts.obs ht m),
    mul_left_comm,left_agree ht u a,moment,mul_comm (FieldProducts.shifted ht v _),mul_assoc]

variable {ht} (A : ScalarTransfer.Model ht)

theorem continuation (u m v : Packet) (p : 0 < d) (h : Fits m d) :
    ∃ W : ℂ × ℂ → ℂ, DifferentiableOn ℂ W HeatInsertions.tube ∧
      (∀ s r : ℝ, 0 < s → 0 < r →
        W (TwoTimeLimit.euclidean s r) = (moment ht u m v d s r : ℂ)) ∧
      ∀ z ∈ HeatInsertions.tube, Tendsto
        (fun n => SlabMoments.approx A (window ht m p h) u v n z) atTop (𝓝 (W z)) := by
  obtain ⟨a,b,c⟩ := SlabMoments.reconstruction A (window ht m p h) u v
  exact ⟨_,a,fun s r hs hr => (c s r hs hr).trans (match_time ht u m v p h hs hr),b⟩

end
end FromAxioms.ThreePackets
