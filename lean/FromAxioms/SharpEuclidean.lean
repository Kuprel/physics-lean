import FromAxioms.SharpDerivative

/-!
# Axis values at arbitrary ordered sharp times

On an imaginary-time configuration the ordered scalar moment equals
the ordinary interacting correlation. The formula also applies with
one spatial profile replaced while the other insertions are held fixed.
-/
namespace FromAxioms.SharpEuclidean
open TimeGaps (Points gaps)
open SectionDecay (Profiles Tests Times q)
open SliceMaps (Spatial word)
open SliceChain (fill)
open FiniteTube (axis)
open SharpAnalytic (M tube)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open BulkState (algebra state)
open SliceField (field)
open SliceSections (sectionAt)
open Complex Function Finset
noncomputable section
variable {k : ℕ} {ι : Type} {t : ℝ} {ht : Weak t}

def gapsR (s : Times k) : Times k := fun i => -(gaps 0 (axis s) i).im

theorem gaps_axis (s : Times k) : gaps 0 (axis s) = axis (gapsR s) := by
  funext i
  apply Complex.ext
  · simp only [gapsR,gaps,TimeGaps.previous,axis]
    split_ifs <;> simp
  simp [axis,gapsR]

theorem axis_mem {s : Times k} (h : axis s ∈ tube k) : ∀ i, 0 < gapsR s i :=
  fun i => neg_pos.mpr (h i)

theorem product (ht : Weak t) (d : ι → ℝ) (b : Fin k → Option ι)
    (p : ℝ) (s : Times k) (g : Profiles k)
    (h : ∀ i, fill d (b i) = -(gaps (-(p:ℂ)*I) (axis s) i).im) :
    SliceOrdinary.product ht d 1 p (word b g) = ∏ i, field ht (s i) (g i).val := by
  induction k generalizing p with
  | zero => simp [word,SliceOrdinary.product]
  | succ k ih =>
    have e : p + fill d (b 0) = s 0 := by
      rw [h,TimeGaps.zero_gap]
      simp [axis]
    have a (i : Fin k) : fill d (b i.succ) =
        -(gaps (-(s 0:ℂ)*I) (axis (fun j : Fin k => s j.succ)) i).im := by
      rw [h,TimeGaps.tail_gap]
      rfl
    rw [word,List.ofFn_succ,SliceOrdinary.product,one_mul,e,SliceMaps.section_choose,
      Fin.prod_univ_succ]
    exact congrArg (field ht (s 0) (g 0).val * ·)
      (ih (fun i => b i.succ) (s 0) _ (fun i => g i.succ) a)

variable (A : Model ht) {s : Times k}

theorem identify (h : axis s ∈ tube k) (g : Profiles k) :
    M A (axis s) g = ↑(state ht (∏ i, field ht (s i) (g i).val)) := by
  have e (i : Fin k) : fill (gapsR s) (some i) = -(gaps (-(0:ℂ)*I) (axis s) i).im := by
    simp [gapsR,fill]
  have b := axis_mem h
  have j := SliceSplit.heat A [] none (word some g) (gapsR s) b
  rw [SliceSplit.split,fill,SliceSplit.at_zero,SliceSplit.flip_axis,
    SliceTube.empty A (SliceTube.axis_mem b),SliceOrdinary.product,one_mul,fill,
    product ht (gapsR s) some 0 s g e] at j
  rw [M,SharpAnalytic.read A h,gaps_axis]
  exact j

def others (ht : Weak t) (s : Times k) (g : Profiles k) (i : Fin k) :=
  ∏ j ∈ univ.erase i, field ht (s j) (g j).val

theorem one_slot {i : Fin k} {u : ℝ} (h : axis (update s i u) ∈ tube k)
    (g : Profiles k) (a : Spatial) :
    M A (axis (update s i u)) (update g i a) =
      ↑(state ht (field ht u a.val * others ht s g i)) := by
  rw [identify A h,← mul_prod_erase _ _ (mem_univ i),update_self,update_self]
  have e : (∏ j ∈ univ.erase i, field ht (update s i u j) (update g i a j).val) =
      others ht s g i := by
    apply prod_congr rfl
    intro j hj
    rw [update_of_ne (mem_erase.mp hj).1,update_of_ne (mem_erase.mp hj).1]
  rw [e]

theorem axis_change (s : Times k) (i : Fin k) (u r : ℝ) :
    axis (update s i r) = SharpAnalytic.slide (axis (update s i u)) i (-I) u r := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [SharpAnalytic.slide,SharpAnalytic.change,axis,update_self]
    ring
  simp only [SharpAnalytic.slide,SharpAnalytic.change,axis,update_of_ne h]

theorem product_test (h : axis s ∈ tube k) (F : Tests k) :
    M A (axis s) (q s F) =
      ↑(state ht (∏ i, SliceSections.insert ht (F i) (s i))) :=
  identify A h _

end
end FromAxioms.SharpEuclidean
