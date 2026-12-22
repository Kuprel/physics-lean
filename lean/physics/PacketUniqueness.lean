import math.PacketUniqueness
import physics.ThreePacketBoundary

/-!
# The two-time scalar boundary is fixed by the Euclidean moments

Analytic uniqueness in each gap fixes the function throughout the tube.
Testing then transfers every finite linear identity of Euclidean moments
to the corresponding real-time distributions. No choice of Hilbert
completion, clipping procedure or continuation enters the specification.
-/
namespace Theory.PacketUniqueness
open TubeEdge HeatInsertions HeatBoundary SchwartzEdge
open TwoTimeLimit (euclidean)
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {M N : Moments} {L R : Distribution}

open ThreePackets
open FieldProducts (Packet)
open SmearFourth (Weak)
variable {t d : ℝ} (ht : Weak t) (u m v : Packet)

def data (d : ℝ) : Moments := fun s r => (moment ht u m v d s r : ℂ)

theorem realize (A : ScalarTransfer.Model ht) (b : 0 < d) (h : Fits m d) :
    ∃ L : Distribution, Represents (data ht u m v d) L ∧
      ∀ p : Test, Tendsto (pairing (slice (ScalarTube.continuation A u m v b h)) p)
        (𝓝[>] 0) (𝓝 (L p)) := by
  obtain ⟨a,e,g⟩ := ScalarTube.reconstruction A u m v b h
  obtain ⟨L,j⟩ := ThreePacketBoundary.boundary A u m v b h
  have k (p : Test) : Tendsto (pairing (slice (ScalarTube.continuation A u m v b h)) p)
      (𝓝[>] 0) (𝓝 (L p)) := by
    unfold pairing slice
    simp_rw [coords]
    exact j p
  exact ⟨L,⟨_,a,e,fun p _ => SchwartzEdge.integrable (family a g) p,k⟩,k⟩

theorem canonical (b : 0 < d) (h : Fits m d) :
    ∃! L : Distribution, Represents (data ht u m v d) L := by
  obtain ⟨L,a,_⟩ := realize ht u m v (ScalarTransfer.build ht) b h
  exact ⟨L,a,fun _ j => unique j a (fun _ _ _ _ => rfl)⟩

end
end Theory.PacketUniqueness
