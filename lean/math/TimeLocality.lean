import math.PlaneFocus

/-!
# Locality at every position of a field word

The argument works for arbitrary Schwartz spectators. Only the two
tests that are to be interchanged are localized.
-/
namespace Theory.TimeLocality
open Filter Topology Function
open BulkDistribution (Test)
open SectionDecay (Tests)
open PlaneSeparation (Separated)

open PlaneFocus (focus truncate)
noncomputable section
variable {m n : ℕ} {t : ℝ}

abbrev cut (m n : ℕ) : OrderCut := ⟨m,n⟩

def pack (L : Tests m) (R : Tests n) (f g : Test) : Tests (cut m n).size :=
  TimeGram.pair (Fin.cons f (TimeBlocks.reverse L)) (Fin.cons g R)

theorem left (L : Tests m) (R : Tests n) (f g : Test) :
    pack L R f g (cut m n).i = f := by
  rw [← (cut m n).left_zero (pack L R f g),pack,OrderCut.left_pair,Fin.cons_zero]

theorem right (L : Tests m) (R : Tests n) (f g : Test) :
    pack L R f g (cut m n).j = g := by
  rw [← (cut m n).right_zero (pack L R f g),pack,OrderCut.right_pair,Fin.cons_zero]

theorem swap (L : Tests m) (R : Tests n) (f g : Test) :
    pack L R f g ∘ (cut m n).flip = pack L R g f := by
  rw [← (cut m n).pair (pack L R f g ∘ _),OrderCut.left_flip,OrderCut.right_flip,
    left,right,pack,OrderCut.left_pair,OrderCut.right_pair,Fin.update_cons_zero,Fin.update_cons_zero]
  rfl

theorem word (L : Tests m) (R : Tests n) (f g : Test) :
    List.ofFn (pack L R f g) = List.ofFn L ++ f::g::List.ofFn R := by
  rw [pack,TimeGram.pair,List.ofFn_fin_append,TimeBlocks.reverse_list,List.ofFn_succ,
    List.ofFn_succ]
  simp [TimeBlocks.reverse_list]

theorem cons_cont {X : Type} [TopologicalSpace X] {f : X → Test} (h : Continuous f)
    (u : Tests m) : Continuous (fun x => (Fin.cons (f x) u : Tests (m+1))) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using h
  | succ i => simp only [Fin.cons_succ]; exact continuous_const

theorem continuous (L : Tests m) (R : Tests n) :
    Continuous (fun p : Test × Test => pack L R p.1 p.2) := by
  apply continuous_pi
  intro i
  change Fin (m+1+(n+1)) at i
  cases i using Fin.addCases with
  | left a =>
    simp only [pack,TimeGram.pair,Fin.append_left,TimeBlocks.reverse]
    exact (continuous_apply a.rev).comp (cons_cont continuous_fst _)
  | right a =>
    simp only [pack,TimeGram.pair,Fin.append_right]
    exact (continuous_apply a).comp (cons_cont continuous_snd _)

end
end Theory.TimeLocality
