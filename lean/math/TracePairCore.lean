import math.TracePairMaps
import math.PairWeights

/-!
# Using the original closed trace fields on polynomial inputs

The trace words span all polynomial singlets before completion.
Consequently every polynomial gives a point in the original field
graph and a test of the graph in the opposite direction.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open Submodule FieldGraph
open RelativeGraph (vec)
open scoped InnerProductSpace

def letter {n : ℕ} (h : 2 ≤ n) (b : Bool) : Letter n := (pair h,b)

theorem flipped {n : ℕ} (h : 2 ≤ n) (b : Bool) : flip (letter h b) = letter h (!b) := rfl

variable {n : ℕ} [NeZero n]

def act (h : 2 ≤ n) (b : Bool) : Module.End ℂ (singlets n) :=
  if b then multiply n else lowerPair h

def asWord (w : List (Letter n)) : singlets n := ⟨matrixWord w,matrixWord_mem w⟩

theorem act_word (h : 2 ≤ n) (b : Bool) (w : List (Letter n)) :
    act h b (asWord w) = asWord (letter h b :: w) := by
  cases b
  · apply Subtype.ext
    exact (lower_square (matrixWord_mem w)).symm
  · rfl

theorem algebraic_span (f : singlets n) :
    f ∈ span ℂ (Set.range (asWord (n := n))) := by
  let V := (singlets n).val.toLinearMap
  have e : (span ℂ (Set.range (asWord (n := n)))).map V =
      span ℂ (Set.range (matrixWord (n := n))) := by
    rw [map_span,← Set.range_comp]
    rfl
  have g := word_span f.property
  rw [← e] at g
  obtain ⟨x,hx,ex⟩ := g
  rwa [← show x = f from Subtype.ext ex]

theorem in_graph (h : 2 ≤ n) (b : Bool) (f : singlets n) :
    vec (matrixVector n f) (matrixVector n (act h b f)) ∈ graph matrixState (letter h b) := by
  have e := algebraic_span f
  induction e using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w,rfl⟩ := hf
    rw [act_word]
    exact FieldGraph.generator matrixState (letter h b) w
  | zero =>
    rw [map_zero,map_zero,map_zero]
    exact (graph _ _).zero_mem
  | add f g _ _ a d =>
    rw [map_add,map_add,map_add]
    exact (graph _ _).add_mem a d
  | smul c f _ a =>
    rw [map_smul,map_smul,map_smul]
    exact (graph _ _).smul_mem c a

theorem graph_test (h : 2 ≤ n) (b : Bool) {x y : MatrixSpace n}
    (e : vec x y ∈ graph matrixState (letter h b)) (f : singlets n) :
    ⟪matrixVector n f,y⟫_ℂ = ⟪matrixVector n (act h (!b) f),x⟫_ℂ := by
  have s := algebraic_span f
  induction s using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w,rfl⟩ := hf
    have t := (matrix_core n).test (letter h b) w e
    rw [flipped] at t
    rw [act_word,← inner_conj_symm,← inner_conj_symm _ x]
    exact congrArg _ t
  | zero => simp
  | add _ _ _ _ a d => rw [map_add,map_add,map_add,inner_add_left,inner_add_left,a,d]
  | smul _ _ _ a => rw [map_smul,map_smul,map_smul,inner_smul_left,inner_smul_left,a]

end
end Theory.MatrixOscillator.PairMode
