import math.TimeFlux
import math.SliceIntegral
import math.SignalEdge
import math.SchwingerBlocks

/-!
# Euclidean restriction and real boundary of the same holomorphic function

For every degree, integrate the restriction to imaginary times against
ordered Euclidean tests. It agrees with the full lattice limit. The real
boundary is the vacuum distribution on unrestricted spacetime tests.
-/
namespace Theory.TimeEuclidean
open Filter Topology MeasureTheory Complex
open BulkDistribution (Plane)

open SectionDecay (Times Tests Profiles q)
open TimeGaps (positions Points gaps)
open SharpAnalytic (tube)

open FiniteTube (axis)
open SliceIntegral (CompactTime)
open SchwingerBlocks (Reads)

noncomputable section
variable {k : ℕ} {t : ℝ}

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

end
end Theory.TimeEuclidean
