import FromAxioms.OrderHalf

/-!
# Factorization through a single complex gap

Translate the two blocks to put their adjoining insertions at the cut.
The scalar moment then factors through one contraction. Its limit as
the gap approaches zero commutes with exchanging the adjoining tests
when their real times agree.
-/
namespace FromAxioms.OrderCut
open Function Complex
open TimeGaps (positions sequence)
open SectionDecay (Times Profiles)
open TimePlane (place)
open TimeGram (depth)
open OrderHalf (half row)
open SlicePath (ket Origin move reflected)
open ComplexClock (E)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable (c : OrderCut) {t y δ : ℝ} {ht : Weak t} (A : Model ht)

def factor (r : Times c.size) (y δ : ℝ) (g : Profiles c.size) :=
  ⟪half A (c.left r) y (c.left g),E A (c.central r δ) (half A (c.right r) y (c.right g))⟫_ℂ

theorem combine (r : Times c.size) (y δ : ℝ) (g : Profiles c.size) :
    sequence (place r (c.depths y δ)) g =
      move (depth (c.m+1) y) (reflected (row (c.left r) y (c.left g)) ++
        move (offset y δ) (row (c.right r) y (c.right g))) := by
  have l := fun i => TimeGram.left i (c.left r) (c.right r) y
  have a := fun i => TimeGram.right i (c.left r) (c.right r) y
  rw [c.pair] at l a
  unfold row TimeGaps.sequence move reflected
  rw [List.map_append,List.map_reverse,List.map_ofFn,List.map_map,List.map_ofFn,
    List.map_ofFn,← TimeBlocks.reverse_list,← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left,c.at_left,l]
    simp only [TimeBlocks.reverse,comp_apply,OrderCut.left,OrderCut.l,Fin.rev_rev]
  | right i =>
    rw [Fin.append_right,c.at_right,a]
    simp only [comp_apply,OrderCut.right,OrderCut.r,add_right_comm]

theorem factorization (r : Times c.size) (p : 0 < y) (a : 0 < δ) (g : Profiles c.size) :
    c.factor A r y δ g = SharpAnalytic.M A (place r (c.depths y δ)) g := by
  let v := row (c.right r) y (c.right g)
  let b := positions (c.right r) y 0
  let l := positions (c.left r) y 0
  let u := offset y δ
  have h : Origin (b+u) (move u v) := by
    rw [Origin,SlicePath.translate]
    exact OrderHalf.origin _ p _
  have d : SliceRun.Good (b+u-conj l) := by
    rw [show b+u-conj l = c.central r δ from c.central_eq r y δ]
    exact Or.inr (by rw [central_im]; exact neg_lt_zero.mpr a)
  have j : ket A (conj l) (move u v) =
      E A (c.central r δ) (half A (c.right r) y (c.right g)) := by
    rw [SlicePath.start A d h,show b+u-conj l = c.central r δ from c.central_eq r y δ]
    have e : ket A (b+u) (move u v) = ket A b v := by rw [ket,SlicePath.translate]; rfl
    rw [e]
    exact congrArg (E A _) (OrderHalf.relative_ket A _ p _)
  rw [SharpAnalytic.equal A (TimePlane.horizontal (c.ordered p a) r),c.combine,
    SlicePath.invariant,← SlicePath.gram A (OrderHalf.origin (c.left r) p (c.left g))
      (SlicePath.advance d h),OrderHalf.relative_ket A _ p,j]
  rfl

theorem diagonal {r : Times c.size} (e : r c.i = r c.j) (p : 0 < y) (g : Profiles c.size) :
    c.factor A r y 0 g = c.factor A r y 0 (g ∘ c.flip) := by
  have d : c.central r 0 = 0 := by simp [central,e]
  obtain ⟨u,hu,l⟩ := OrderHalf.separate A (c.left r) p (c.left g)
  obtain ⟨v,hv,b⟩ := OrderHalf.separate A (c.right r) p (c.right g)
  have L := l (c.left g 0)
  have R := b (c.right g 0)
  rw [update_eq_self,c.left_zero] at L
  rw [update_eq_self,c.right_zero] at R
  simp only [factor,d,ComplexClock.zero,c.left_flip,c.right_flip]
  have l' := l (g c.j)
  have b' := b (g c.i)
  simp only [l',b',L,R]
  exact SliceRun.commute A hu hv _ _

end
end FromAxioms.OrderCut
