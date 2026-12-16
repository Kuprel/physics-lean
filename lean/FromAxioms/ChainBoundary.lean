import FromAxioms.ChainTube
import FromAxioms.FiniteCutoff

/-!
# Real-time limits of arbitrary finite scalar chains

The readout at finite height uses only unitary time evolution and
bounded insertions. All relative times are tested together. The same
limit is obtained with zero imaginary parts, with independent strictly
positive depths after clipping is removed, or with both limits taken
simultaneously. The packets themselves are fixed in these statements.
-/
namespace FromAxioms.ChainBoundary
open FiniteEdge (Test embed)
open FiniteCutoff (test approach)
open ScalarChain ChainTube
open ScalarHamiltonian (realTime H vacuum)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open FieldProducts (ket Packet)
open Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {ι : Type} [Fintype ι] {t : ℝ} {ht : Weak t} (A : Model ht)
  (j : ι) (v u : Packet) (w : List (Slab ι))

def matrix (n : ℕ) (x : ι → ℝ) :=
  ⟪ket A u,HeatWords.run (fun i => (realTime A).U (x i)) (ket A v) (operators A j n w)⟫_ℂ

def readout (p : Test ι) (n : ℕ) := ∫ x, p x * matrix A j v u w n x

theorem real (n : ℕ) (p : Test ι) :
    test (amplitude A j v u w n) p 0 = readout A j v u w p n := by
  have e : FiniteTube.axis (0:ι → ℝ) = 0 := by funext i; simp [FiniteTube.axis]
  have a (x : ι → ℝ) : amplitude A j v u w n (embed x) = matrix A j v u w n x := by
    unfold amplitude ScalarChain.vector
    rw [show embed x = (fun i => (x i:ℂ)) from rfl,HeatWords.real_time]
    rfl
  simp only [test,readout,e,add_zero,a]

def Reconstructs (L : Test ι →L[ℂ] ℂ) : Prop :=
  let W := continuation A j v u w
  DifferentiableOn ℂ W (HeatWords.domain ι) ∧
  (∀ s : ι → ℝ, (∀ i, 0 < s i) → W (axis s) = moment ht j v u w s) ∧
  ∀ p : Test ι,
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖L p - readout A j v u w p n‖ ≤ C*TubeGrowth.ratio^n) ∧
    Tendsto (readout A j v u w p) atTop (𝓝 (L p)) ∧
    Tendsto (test W p) (approach ι) (𝓝 (L p)) ∧
    Tendsto (fun a : ℕ × (ι → ℝ) => test (amplitude A j v u w a.1) p a.2)
      (atTop ×ˢ 𝓝[≥] (0:ι → ℝ)) (𝓝 (L p))

theorem reconstruction : ∃ L, Reconstructs A j v u w L := by
  obtain ⟨_,f⟩ := family A j v u w
  obtain ⟨L,l⟩ := FiniteCutoff.boundary f
  refine ⟨L,holomorphic A j v u w,euclidean A j v u w,fun p => ?_⟩
  obtain ⟨⟨C,c,b⟩,t,e,k⟩ := l p
  exact ⟨⟨C,c,fun n => by rw [← real]; exact b n⟩,
    t.congr (fun n => real A j v u w n p),e,k⟩

/-- One weak-coupling interval and one state work for every finite chain,
the spectral gap and the connected real-time four-point witness. -/
theorem construction :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ ht : Weak t,
      let A := ScalarTransfer.build ht
      IsSelfAdjoint (H A) ∧ Stone.generator (realTime A) = H A ∧
      (∀ x, (x,0) ∈ (H A).graph → ∃ c : ℂ, x = c • vacuum A) ∧
      (∀ r ∈ Set.Ioo (0:ℝ) (1/16), (r:ℂ) ∉ EuclideanGap.spectrum (H A)) ∧
      (∀ᶠ r : ℝ in 𝓝 0, (⟪FieldProducts.ket A (ConnectedBoundary.packet 1),
        (realTime A).U r (ConnectedBoundary.cubic A)⟫_ℂ).re < 0) ∧
      ∀ (ι : Type) [Fintype ι] (j : ι) (v u : Packet) (w : List (Slab ι)),
        ∃ L, Reconstructs A j v u w L := by
  obtain ⟨ε,p,k⟩ := ConnectedBoundary.continuation
  refine ⟨ε,p,fun t q => ?_⟩
  obtain ⟨ht,_,_,_,_,_,j⟩ := k t q
  let A := ScalarTransfer.build ht
  exact ⟨ht,HeatGenerator.self_adjoint (ScalarHamiltonian.flow A),ScalarHamiltonian.generates A,
    ScalarHamiltonian.only_vacuum A,(ScalarHamiltonian.gap A).2.2,j,
    fun _ _ j v u w => reconstruction A j v u w⟩

end
end FromAxioms.ChainBoundary
