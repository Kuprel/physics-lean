import FromAxioms.HeppSector

/-!
# Positive denominators for every massive Euclidean sector

The first Symanzik polynomial is the sum over spanning trees. The
kinematic polynomial is the sum over spanning two-forests with squared
Euclidean momentum through the cut. The only graph facts needed are
tree exchange and extension of each two-forest to a tree. The proof
also allows vanishing squared momenta.
-/
namespace FromAxioms.SymanzikSector
open Finset HeppTrees HeppSector FaceTaylor
noncomputable section
variable {n : ℕ}

structure Graph (n : ℕ) where
  trees : Trees (Edge n)
  loops : ℕ
  homogeneous : ∀ T ∈ trees.bases, (univ \ T).card = loops
  cuts : Finset (Finset (Edge n))
  extend : ∀ F ∈ cuts, ∃ T ∈ trees.bases, F ⊆ T
  momentumSq : Finset (Edge n) → ℝ
  euclidean : ∀ F ∈ cuts, 0 ≤ momentumSq F
  massSq : Edge n → ℝ
  massive : ∀ e, 0 < massSq e

namespace Graph
variable (G : Graph n) (w : Order n)

def mass (x : Point (Edge n)) := ∑ e, G.massSq e * line w e x
def U (x : Point (Edge n)) := ∑ B ∈ G.trees.bases, monomial w B x
def V (x : Point (Edge n)) := ∑ F ∈ G.cuts, G.momentumSq F * monomial w F x

theorem mass_regular : Regular (G.mass w) :=
  Regular.sum _ (F := fun e x => G.massSq e * line w e x)
    (fun e _ => (Regular.const _).mul (line_regular w e))

theorem mass_pos (x : Point (Edge n)) (hx : x ∈ cube _) : 0 < G.mass w x := by
  let e := w.symm (Fin.last n)
  have h := single_le_sum (s := univ) (f := fun i => G.massSq i * line w i x)
    (fun i _ => mul_nonneg (G.massive i).le (line_nonneg w i hx)) (mem_univ e)
  exact lt_of_lt_of_le (mul_pos (G.massive e) (by rw [show e = _ from rfl,largest]; norm_num)) h

variable (T : Finset (Edge n))

def treePart (x : Point (Edge n)) := ∑ B ∈ G.trees.bases, reduced w T B x
def cutPart (x : Point (Edge n)) := ∑ F ∈ G.cuts, G.momentumSq F * reduced w T F x

theorem tree_regular : Regular (G.treePart w T) :=
  Regular.sum _ (F := fun B => reduced w T B) (fun B _ => regular w T B)

theorem cut_regular : Regular (G.cutPart w T) :=
  Regular.sum _ (F := fun F x => G.momentumSq F * reduced w T F x)
    (fun F _ => (Regular.const _).mul (regular w T F))

theorem tree_pos (ht : T ∈ G.trees.bases) (x : Point (Edge n)) (hx : x ∈ cube _) :
    0 < G.treePart w T x := by
  have h := single_le_sum (s := G.trees.bases) (f := fun B => reduced w T B x)
    (fun B _ => nonneg w T B hx) ht
  exact lt_of_lt_of_le (by simp [reduced]) h

theorem cut_nonneg (x : Point (Edge n)) (hx : x ∈ cube _) :
    0 ≤ G.cutPart w T x :=
  sum_nonneg fun F hF => mul_nonneg (G.euclidean _ hF) (nonneg w T F hx)

theorem factor (best : G.trees.Best (weight w) T) (x : Point (Edge n)) :
    G.U w x = leading w T x * G.treePart w T x ∧
    G.V w x = leading w T x * G.cutPart w T x := by
  constructor
  · unfold U treePart
    rw [mul_sum]
    exact sum_congr rfl fun B hb => extract (minimum best hb) x
  · unfold V cutPart
    rw [mul_sum]
    apply sum_congr rfl
    intro F hf
    obtain ⟨B,hb,hs⟩ := G.extend F hf
    rw [extract (fun i => (minimum best hb i).trans (HeppSector.monotone w hs i)) x]
    ring

end Graph
end
end FromAxioms.SymanzikSector
