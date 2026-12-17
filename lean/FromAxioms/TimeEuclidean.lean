import FromAxioms.TimeDisintegration
import FromAxioms.SignalEdge
import FromAxioms.SchwingerBlocks

/-!
# Euclidean restriction and real boundary of the same holomorphic function

For every degree, integrate the restriction to imaginary times against
ordered Euclidean tests. It agrees with the full lattice limit. The real
boundary is the vacuum distribution on unrestricted spacetime tests.
-/
namespace FromAxioms.TimeEuclidean
open Filter Topology MeasureTheory Complex
open BulkDistribution (Plane Φ)
open BulkState (state)
open SectionDecay (Times Tests Profiles q)
open TimeGaps (positions Points gaps)
open SharpAnalytic (tube M)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open FiniteTube (axis)
open SliceIntegral (CompactTime)
open SchwingerBlocks (Reads)
open TimeDisintegration (value)
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t} (A : Model ht)

def Ordered (F : Tests k) : Prop :=
  ∀ x : Fin k → Plane, (∀ i, F i (x i) ≠ 0) →
    (∀ i, 0 < (x i).1) ∧ StrictMono (fun i => (x i).1)

theorem axis_mem {s : Times k} (a : ∀ i, 0 < s i) (h : StrictMono s) :
    axis s ∈ tube k := by
  intro i
  change (gaps 0 (axis s) i).im < 0
  unfold gaps TimeGaps.previous
  split_ifs with p
  · have b : s ⟨i.val-1,by omega⟩ < s i := h (show i.val-1 < i.val by omega)
    rw [sub_im]
    simp only [axis,mul_im,neg_im,neg_re,ofReal_re,ofReal_im,I_im,I_re,mul_one,mul_zero,
      add_zero]
    linarith only [b]
  simpa [axis] using a i

def onAxis (W : Points k → Profiles k → ℂ) (F : Tests k) (s : Times k) : ℂ :=
  (axis ⁻¹' tube k).indicator (fun u => W (axis u) (q u F)) s

theorem equality {F : Tests k} (h : Ordered F) :
    onAxis (M A) F = value ht F 1 := by
  classical
  funext s
  by_cases p : axis s ∈ tube k
  · rw [onAxis,Set.indicator_of_mem (show s ∈ axis ⁻¹' tube k from p),
      SharpEuclidean.product_test A p,value,one_mul]
    rfl
  rw [onAxis,Set.indicator_of_notMem (show s ∉ axis ⁻¹' tube k from p)]
  have d : ∃ i, ∀ x : ℝ, F i (s i,x) = 0 := by
    by_contra! a
    choose x u using a
    obtain ⟨b,c⟩ := h (fun i => (s i,x i)) u
    exact p (axis_mem b c)
  obtain ⟨i,b⟩ := d
  exact (TimeDisintegration.absent ht (F := F) _ (s := s) (i := i) b).symm

theorem integral {F : Tests k} (c : ∀ i, CompactTime (F i)) (h : Ordered F) :
    Integrable (onAxis (M A) F) volume ∧
    (∫ s, onAxis (M A) F s) = ↑(state ht (∏ i, Φ ht (F i))) := by
  rw [equality A h]
  exact ⟨TimeDisintegration.integrable ht c _,by rw [TimeDisintegration.equality ht c,one_mul]⟩

theorem lattice (hs : 2*t ≤ UniformClustering.radius) {F : Tests k}
    (c : ∀ i, CompactTime (F i)) (h : Ordered F) :
    Tendsto (fun n => (SchwingerGrowth.sample t n (SchwingerGrowth.tensor (fun i => F i)) : ℂ))
      atTop (𝓝 (∫ s, onAxis (M A) F s)) := by
  rw [(integral A c h).2]
  exact (continuous_ofReal.tendsto _).comp (SchwingerBlocks.pure ht hs F)

/-- Independence of the exterior interaction profile. The profile may
vary with the mesh, provided it eventually fills each bounded window. -/
theorem growing (hs : 2*t ≤ UniformClustering.radius) {F : Tests k}
    (c : ∀ i, CompactTime (F i)) (h : Ordered F)
    {w : ∀ n, QuarticLattice.Site n → ℝ} (hw : ∀ n, WindowGeometry.Region (w n))
    (e : BulkRotation.Exhaust w) (R : GreenLimit.Rotation) :
    Tendsto (fun n => (RegionProducts.moment (hw n) t Finset.univ
      (fun i => FreeKernel.pull R (F i)) : ℂ)) atTop
      (𝓝 (∫ s, onAxis (M A) F s)) := by
  rw [(integral A c h).2]
  exact (continuous_ofReal.tendsto _).comp (BulkRotation.growing ht hs hw e Finset.univ F R)

theorem boundary (F : Tests k) :
    Tendsto (fun y => ∫ s, M A (positions s y) (q s F)) (𝓝[>] (0:ℝ))
      (𝓝 (TimeWords.W A (List.ofFn F))) := by
  simpa only [TimeSample.sample,TimePlane.positions,TimeBoost.read] using TimeBoost.boundary A F

end
end FromAxioms.TimeEuclidean
