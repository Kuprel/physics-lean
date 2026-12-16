import FromAxioms.GradedOrdering

/-!
# Extracting the tree contribution

Use one vertex for each interaction or external insertion. Parallel
lines and self-contractions must still count toward the number of
propagators. The underlying simple graph is a tree and no lines
collapse precisely when the connected diagram has V−1 propagators.
-/
namespace FromAxioms.Diagrams
noncomputable section

variable {F : Type*}
variable {V : Type*} (owner : F → V)
open scoped Classical

def edges (d : Diagram F) : List (Sym2 V) :=
  d.map fun e => s(owner e.first,owner e.last)

def graph (d : Diagram F) := SimpleGraph.fromEdgeSet ((edges owner d).toFinset : Set (Sym2 V))

def IsTree (d : Diagram F) : Prop :=
  (graph owner d).IsTree ∧ Nat.card (graph owner d).edgeSet = d.length

theorem edge_bound (d : Diagram F) : Nat.card (graph owner d).edgeSet ≤ d.length := by
  rw [graph,SimpleGraph.edgeSet_fromEdgeSet,Nat.card_coe_set_eq]
  refine (Set.ncard_le_ncard Set.sdiff_subset).trans ?_
  rw [Set.ncard_coe_finset]
  simpa [edges] using (edges owner d).toFinset_card_le

variable [Finite V]

theorem tree_iff (d : Diagram F) : IsTree owner d ↔
    (graph owner d).Connected ∧ d.length+1 = Nat.card V := by
  rw [IsTree,SimpleGraph.isTree_iff_connected_and_card]
  have h := edge_bound owner d
  constructor
  · rintro ⟨⟨hc,he⟩,ha⟩
    exact ⟨hc,by omega⟩
  · rintro ⟨hc,he⟩
    have hv := hc.card_vert_le_card_edgeSet_add_one
    exact ⟨⟨hc,by omega⟩,by omega⟩

variable {A : Type*} [Ring A] [Algebra ℂ A] (D : Free F A) (t : F → ℝ) (x : List F)

def trees := (pairings t x).filter (IsTree owner)

def disconnected := ∑ d ∈ pairings t x with ¬ (graph owner d).Connected, amplitude D t x d

theorem tree_expansion (h : x.length + 2 = 2 * Nat.card V) :
    orderedValue D t x - disconnected owner D t x =
      ∑ d ∈ trees owner t x, amplitude D t x d := by
  rw [time_ordered_wick,disconnected,sub_eq_iff_eq_add]
  have hf : trees owner t x = (pairings t x).filter (fun d => (graph owner d).Connected) := by
    apply Finset.filter_congr
    intro d hd
    have hc := ((mem_pairings t x d).mp hd).count
    rw [(ordered t x).1.length_eq] at hc
    rw [tree_iff,and_iff_left (by omega)]
  rw [hf]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm


end
end FromAxioms.Diagrams
