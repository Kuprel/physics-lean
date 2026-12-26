import math.OrderDepth

/-!
# Vectors starting at the cut

The first sharp field has zero incoming gap. Its spatial test may be
changed while the rest of the vector is held fixed.
-/
namespace Theory.OrderHalf
open Complex Function
open TimeGaps (positions point sequence)
open SectionDecay (Times Profiles)
open SliceRun (Row Regular decode)
open SliceMaps (Spatial choose word)
open SlicePath (path Origin)

noncomputable section
variable {k : ℕ} {t : ℝ} {y : ℝ}

def label (i : Fin (k+1)) : Option (Fin (k+1)) := if i = 0 then none else some i

def row (r : Times (k+1)) (y : ℝ) (g : Profiles (k+1)) := sequence (positions r y) g

theorem origin (r : Times (k+1)) (p : 0 < y) (g : Profiles (k+1)) :
    Origin (positions r y 0) (row r y g) := by
  have h := SlicePath.ordered (TimeGaps.origin (TimeGaps.below r p) g)
  rwa [SlicePath.Ordered,show SlicePath.first (sequence (positions r y) g) = positions r y 0 by
    rw [TimeGaps.sequence,List.ofFn_succ,SlicePath.first]] at h

theorem relative (r : Times (k+1)) (y : ℝ) (g : Profiles (k+1)) :
    path (positions r y 0) (row r y g) = decode (point r y) (word label g) := by
  rw [row,TimeGaps.diff_list,TimeGaps.sequence,decode,word,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  cases i using Fin.cases with
  | zero => simp [TimeGaps.zero_gap,label,SliceChain.fill]
  | succ i =>
    simp only [point,comp_apply,TimeGaps.next_gap,label,Fin.succ_ne_zero,ite_false,SliceChain.fill]

end
end Theory.OrderHalf
