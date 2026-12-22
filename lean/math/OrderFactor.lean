import math.OrderHalf

/-!
# Factorization through a single complex gap

Translate the two blocks to put their adjoining insertions at the cut.
The scalar moment then factors through one contraction. Its limit as
the gap approaches zero commutes with exchanging the adjoining tests
when their real times agree.
-/
namespace Theory.OrderCut
open Function Complex
open TimeGaps (positions sequence)
open SectionDecay (Times Profiles)
open TimePlane (place)
open TimeGram (depth)
open OrderHalf (row)
open SlicePath (Origin move reflected)

open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable (c : OrderCut) {t y δ : ℝ}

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

end
end Theory.OrderCut
