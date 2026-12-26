import physics.ConnectedBoundary
import physics.PacketUniqueness
import physics.ThreePacketBoundary
import physics.RealCutoff

/-!
# Real-time scalar matrix elements with the middle cutoff removed

For fixed packets, the tested matrix elements of the clipped insertion
converge geometrically at real times. The same distribution is obtained
by taking the two complex depths to zero independently. The middle
clipping and the two depths may also be removed together.
-/
namespace Theory.ScalarRealTime
open TubeEdge ThreePackets
open ScalarHamiltonian (K realTime H vacuum)
open FieldProducts (Packet)
open RealCutoff (test approach)
open TwoTimeLimit (height euclidean)
open SmearFourth (Weak)
open ScalarTransfer (Model)
open Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {t d : ℝ} {ht : Weak t} (A : Model ht) (u m v : Packet) (b : 0 < d) (h : Fits m d)

def insertion (n : ℕ) : K A →L[ℂ] K A :=
  (height n : ℂ) • SlabSpace.operator (SlabSpace.realization ht) A
    (SlabMoments.block (window ht m b h) n)

def matrix (n : ℕ) (x : Times) :=
  ⟪FieldProducts.ket A u, (realTime A).U x.1
    (insertion A m b h n ((realTime A).U x.2 (FieldProducts.ket A v)))⟫_ℂ

def readout (p : Test) (n : ℕ) := ∫ x, p x * matrix A u m v b h n x

def clipped := SlabMoments.approx A (window ht m b h) u v

theorem real (n : ℕ) (p : Test) :
    test (clipped A u m v b h n) p 0 = readout A u m v b h p n := by
  unfold test readout
  have e : RealCutoff.offset 0 = 0 := by simp [RealCutoff.offset,euclidean]
  have j (x : Times) : clipped A u m v b h n (embed x) = matrix A u m v b h n x := by
    unfold clipped SlabMoments.approx
    rw [show embed x = ((x.1:ℂ),(x.2:ℂ)) from rfl,HeatInsertions.real_time]
    exact ((congrArg (fun z => ⟪FieldProducts.ket A u,z⟫_ℂ)
      (map_smul ((realTime A).U x.1) (height n : ℂ) _)).trans (inner_smul_right _ _ _)).symm
  simp only [e,add_zero,j]

def Reconstructs (L : Test →L[ℂ] ℂ) : Prop :=
  let W := ScalarTube.continuation A u m v b h
  DifferentiableOn ℂ W HeatInsertions.tube ∧
  (∀ s r : ℝ, 0 < s → 0 < r →
    W (euclidean s r) = (moment ht u m v d s r : ℂ)) ∧
  ∀ p : Test,
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖L p - readout A u m v b h p n‖ ≤ C*TubeGrowth.ratio^n) ∧
    Tendsto (readout A u m v b h p) atTop (𝓝 (L p)) ∧
    Tendsto (test W p) approach (𝓝 (L p)) ∧
    Tendsto (fun a : ℕ × Times => test (clipped A u m v b h a.1) p a.2)
      (atTop ×ˢ 𝓝[≥] (0:Times)) (𝓝 (L p))

theorem reconstruction : ∃ L, Reconstructs A u m v b h L := by
  obtain ⟨L,j⟩ := ThreePacketBoundary.boundary A u m v b h
  obtain ⟨a,e,_⟩ := ScalarTube.reconstruction A u m v b h
  refine ⟨L,a,e,fun p => ?_⟩
  have g := SlabMoments.approximation A (window ht m b h) u v
  have k := ScalarTube.tail A u m v b h
  have q : Tendsto (fun y : ℝ =>
      test (TwoTimeLimit.value (clipped A u m v b h)) p (y,y)) (𝓝[>] 0) (𝓝 (L p)) := by
    simp_rw [RealCutoff.diagonal]
    exact j p
  obtain ⟨c,l,r⟩ := RealCutoff.exchange g k p q
  refine ⟨?_,?_,r,RealCutoff.joint g k p l⟩
  · obtain ⟨C,pC,z⟩ := c
    refine ⟨C,pC,fun n => ?_⟩
    rw [← real]
    exact z n
  · exact l.congr (fun n => real A u m v b h n p)

/-- The weak-coupling interval, the Hamiltonian and all three-packet limits
use one state. The four-point witness tests the real-time evolution near zero. -/
theorem construction :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ ht : Weak t,
      let A := ScalarTransfer.build ht
      IsSelfAdjoint (H A) ∧ Stone.generator (realTime A) = H A ∧
      (∀ x, (x,0) ∈ (H A).graph → ∃ c : ℂ, x = c • vacuum A) ∧
      (∀ r ∈ Set.Ioo (0:ℝ) (1/16), (r:ℂ) ∉ EuclideanGap.spectrum (H A)) ∧
      (∀ᶠ r : ℝ in 𝓝 0, (⟪FieldProducts.ket A (ConnectedBoundary.packet 1),
        (realTime A).U r (ConnectedBoundary.cubic A)⟫_ℂ).re < 0) ∧
      ∀ (u m v : Packet) (d : ℝ) (b : 0 < d) (h : Fits m d), ∃ L, Reconstructs A u m v b h L := by
  obtain ⟨ε,p,k⟩ := ConnectedBoundary.continuation
  refine ⟨ε,p,fun t q => ?_⟩
  obtain ⟨ht,_,_,_,_,_,j⟩ := k t q
  let A := ScalarTransfer.build ht
  exact ⟨ht,HeatGenerator.self_adjoint (ScalarHamiltonian.flow A),ScalarHamiltonian.generates A,
    ScalarHamiltonian.only_vacuum A,(ScalarHamiltonian.gap A).2.2,j,
    fun u m v _ b h => reconstruction A u m v b h⟩

/-- Characterize the joint limit solely by the Euclidean data. In particular
a different Hilbert completion of the same state gives the same distribution. -/
theorem characterization (L : Test →L[ℂ] ℂ) :
    Reconstructs A u m v b h L ↔
      PacketUniqueness.Represents (PacketUniqueness.data ht u m v d) L := by
  obtain ⟨R,c,j⟩ := PacketUniqueness.realize ht u m v A b h
  have identify (S) (a : Reconstructs A u m v b h S) : S = R := by
    apply ContinuousLinearMap.ext
    intro p
    have l := (a.2.2 p).2.2.1
    have t : Tendsto (fun y : ℝ => (y,y)) (𝓝[>] 0) approach :=
      tendsto_id.prodMk tendsto_id
    apply tendsto_nhds_unique (l.comp t)
    have k := j p
    unfold SchwartzEdge.pairing TubeEdge.slice at k
    simpa only [Function.comp_def,RealCutoff.diagonal,TubeEdge.coords] using k
  constructor
  · intro a
    rw [identify L a]
    exact c
  · intro a
    obtain ⟨S,s⟩ := reconstruction A u m v b h
    rw [PacketUniqueness.unique a c (fun _ _ _ _ => rfl),← identify S s]
    exact s

end
end Theory.ScalarRealTime
