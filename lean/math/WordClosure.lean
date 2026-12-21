import math.WordGraphs

/-!
# Closed graphs from adjoint matrix elements

The closed linear span of the labelled graph is the graph of the
closure. The adjoint identity survives passage to both closed graphs.
-/
namespace Theory.WordOperators
noncomputable section
set_option autoImplicit false
open Submodule CyclicIsometry
open scoped InnerProductSpace

variable {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {f g h : I → H}

def closedPairs (f g : I → H) := (pairs f g).topologicalClosure

theorem labelled (f g : I → H) (i : I) : (f i,g i) ∈ closedPairs f g :=
  (pairs f g).le_topologicalClosure (label f g i)

theorem close_first (a : tested f g h) {x y : H × H}
    (u : x ∈ closedPairs f g) (v : y ∈ pairs f h) :
    ⟪x.2,y.1⟫_ℂ = ⟪x.1,y.2⟫_ℂ := by
  have b : IsClosed {z : H × H | ⟪z.2,y.1⟫_ℂ = ⟪z.1,y.2⟫_ℂ} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  exact closure_minimal (fun _ e => extend a e v) b u

theorem close_both (a : tested f g h) {x y : H × H}
    (u : x ∈ closedPairs f g) (v : y ∈ closedPairs f h) :
    ⟪x.2,y.1⟫_ℂ = ⟪x.1,y.2⟫_ℂ := by
  have b : IsClosed {z : H × H | ⟪x.2,z.1⟫_ℂ = ⟪x.1,z.2⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  exact closure_minimal (fun _ e => close_first a u e) b v

theorem closure_graph [CompleteSpace H] (t : Total f) (a : tested f g h) :
    (operator f g).closure.graph = closedPairs f g := by
  rw [← (closable t a).graph_closure_eq_closure_graph,graph t a]
  rfl

theorem closed_test (t : Total f) (a : tested f g h) {x y z : H}
    (p : (x,y) ∈ closedPairs f g) (q : (x,z) ∈ closedPairs f g) : y = z := by
  apply sub_eq_zero.mp
  apply t
  intro i
  rw [inner_sub_right]
  exact sub_eq_zero.mpr ((close_both (reverse a) (labelled f h i) p).symm.trans
    (close_both (reverse a) (labelled f h i) q))

end
end Theory.WordOperators
