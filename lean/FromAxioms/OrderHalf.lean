import FromAxioms.OrderDepth

/-!
# Vectors starting at the cut

The first sharp field has zero incoming gap. Its spatial test may be
changed while the rest of the vector is held fixed.
-/
namespace FromAxioms.OrderHalf
open Complex Function
open TimeGaps (positions point sequence)
open SectionDecay (Times Profiles)
open SliceRun (Row run Regular decode)
open SliceMaps (Spatial choose word)
open SlicePath (ket path Origin)
open SliceTube (V)
open ScalarTransfer (Model)
open SmearFourth (Weak)
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t} {y : ℝ}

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
    simp only [point,comp_apply,TimeGaps.next_gap,label,Fin.succ_ne_zero,if_false,SliceChain.fill]

variable (A : Model ht)

def half (r : Times (k+1)) (y : ℝ) (g : Profiles (k+1)) :=
  V A (word label g) (point r y)

theorem relative_ket (r : Times (k+1)) (p : 0 < y) (g : Profiles (k+1)) :
    ket A (positions r y 0) (row r y g) = half A r y g := by
  rw [ket,relative,SliceRun.run_decode A (TimeGaps.below r p)]
  rfl

theorem separate (r : Times (k+1)) (p : 0 < y) (g : Profiles (k+1)) :
    ∃ u : Row, Regular u ∧ ∀ a : Spatial,
      half A r y (update g 0 a) = run A ((0,choose a)::u) := by
  let z := point r y
  let b := fun i : Fin k => (label i.succ,choose (g i.succ))
  refine ⟨decode z (List.ofFn b),SliceRun.regular (TimeGaps.below r p) _,fun a => ?_⟩
  have e : word label (update g 0 a) = (none,choose a)::List.ofFn b := by
    rw [word,List.ofFn_succ]
    simp only [label,if_true,update_self,b,update_of_ne (Fin.succ_ne_zero _)]
  rw [half,e,← SliceRun.run_decode A (TimeGaps.below r p)]
  rfl

theorem growth (k : ℕ) :
    ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (r : Times (k+1)) (g : Profiles (k+1)) (y : ℝ),
      0 < y → y ≤ 2 → ‖half A r y g‖ * y^d ≤ B*(1+‖r‖)^d * ∏ i, ‖g i‖ :=
  TimeVectors.growth_labels A (k+1) label

theorem cont {X : Type} [TopologicalSpace X] {x : X}
    {r : X → Times (k+1)} {s : X → ℝ} (a : ContinuousAt r x) (b : ContinuousAt s x)
    (p : 0 < s x) (g : Profiles (k+1)) :
    ContinuousAt (fun u => half A (r u) (s u) g) x := by
  have h : Continuous (fun q : Times (k+1) × ℝ => point q.1 q.2) := by
    apply continuous_pi
    intro i
    simp only [TimeGaps.coord]
    split_ifs <;> fun_prop
  exact ((SliceTube.holomorphic A (word label g)).continuousOn.continuousAt
    (FiniteTube.open_domain.mem_nhds (TimeGaps.below (r x) p))).comp
    (f := fun u => point (r u) (s u)) (x := x)
    (h.continuousAt.comp (f := fun u => (r u,s u)) (x := x) (a.prodMk b))

end
end FromAxioms.OrderHalf
