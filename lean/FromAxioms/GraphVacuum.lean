import FromAxioms.TreeDiagrams
import FromAxioms.ComponentSigns

/-!
# Vacuum components of the actual contraction graph

Tag the slots whose vertices belong to a component meeting an external
vertex. No contraction straddles this partition. Each restriction is
again a perfect matching, and the two signed weights multiply with
exactly the fermionic shuffle sign.
-/
namespace FromAxioms.Diagrams
noncomputable section

variable {F : Type*}
open scoped Classical
variable {V : Type*} (p : F → V) (outside : Set V) (d : Diagram F)

def touches (v : V) := ∃ u ∈ outside, (graph p d).Reachable v u

def attached (f : F) := decide (touches p outside d (p f))

theorem internal (e : Line F) (he : e ∈ d) :
    (graph p d).Reachable (p e.first) (p e.last) := by
  by_cases h : p e.first = p e.last
  · rw [h]
  apply SimpleGraph.Adj.reachable
  rw [graph,SimpleGraph.fromEdgeSet_adj]
  exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩),h⟩

theorem partition (e : Line F) (he : e ∈ d) :
    attached p outside d e.first = attached p outside d e.last := by
  have h := internal p d e he
  have hs : touches p outside d (p e.first) ↔ touches p outside d (p e.last) := by
    constructor
    · rintro ⟨v,hv,hr⟩
      exact ⟨v,hv,h.symm.trans hr⟩
    · rintro ⟨v,hv,hr⟩
      exact ⟨v,hv,h.trans hr⟩
  exact decide_eq_decide.mpr hs

theorem split_graph (odd : F → Bool) (c : F → F → ℂ) {x : List F} (h : Matches x d)
    (ho : ∀ e ∈ d, odd e.first = odd e.last) :
    let k := attached p outside d
    Matches (x.filter k) (restrict k d) ∧
    Matches (x.filter (!k ·)) (restrict (!k ·) d) ∧
    weight odd c d = shuffle odd k x * weight odd c (restrict k d) *
      weight odd c (restrict (!k ·) d) :=
  ⟨restrict_matching _ h (partition p outside d),
    restrict_matching _ h (fun e he => congrArg Bool.not (partition p outside d e he)),
    factor_matching _ _ _ h (partition p outside d) ho⟩


end
end FromAxioms.Diagrams
