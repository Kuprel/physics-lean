import FromAxioms.ScalarTube
import FromAxioms.TubeEdge

/-!
# A two-time tempered distribution for three scalar packets

The same function that recovers the unbounded Euclidean moments
gives a tempered distribution of the two relative real times.
The three packets of spacetime smearings are fixed during this limit.
-/
namespace FromAxioms.ThreePacketBoundary
open TubeEdge FieldProducts ThreePackets Set Complex Filter Topology MeasureTheory
open SmearFourth (Weak)
open ScalarTransfer (Model)
noncomputable section

variable {t d : ℝ} {ht : Weak t} (A : Model ht) (u m v : Packet) (b : 0 < d) (h : Fits m d)

/-- Both gaps are tested jointly, including the coincident-time locus. -/
theorem boundary :
    ∃ L : Test →L[ℂ] ℂ, ∀ p : Test,
      Tendsto (fun y : ℝ => ∫ x : Times,
        p x * ScalarTube.continuation A u m v b h (x.1-y*I,x.2-y*I))
          (𝓝[>] 0) (𝓝 (L p)) := by
  obtain ⟨a,_,c⟩ := ScalarTube.reconstruction A u m v b h
  exact TubeEdge.boundary a c

theorem reconstruction :
    ∃ (W : Pair → ℂ) (L : Test →L[ℂ] ℂ),
      DifferentiableOn ℂ W HeatInsertions.tube ∧ TubeGrowth.Growth W m.length ∧
      (∀ s r : ℝ, 0 < s → 0 < r →
        W (TwoTimeLimit.euclidean s r) = (moment ht u m v d s r : ℂ)) ∧
      (∀ z ∈ HeatInsertions.tube, Tendsto
        (fun n => SlabMoments.approx A (window ht m b h) u v n z) atTop (𝓝 (W z))) ∧
      ∀ p : Test, Tendsto (fun y : ℝ => ∫ x : Times, p x * W (x.1-y*I,x.2-y*I))
        (𝓝[>] 0) (𝓝 (L p)) := by
  obtain ⟨a,e,c⟩ := ScalarTube.reconstruction A u m v b h
  obtain ⟨L,j⟩ := boundary A u m v b h
  exact ⟨_,L,a,c,e,(SlabMoments.reconstruction A (window ht m b h) u v).2.1,j⟩

end
end FromAxioms.ThreePacketBoundary
