import math.OverlapBoundary
import math.OverlapTwo

/-!
# Every two of the three readings can be matched by commuting qubits

The pair of states used for a two-reading match may depend on
the omitted reading.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {f u v a b d e w t : ℝ}

open Matrix RenyiRange
open scoped ComplexOrder MatrixOrder

theorem fourth_identity (d e w : ℝ) :
    (nodes w d e 2-(nodes w d e 1)^2)*(nodes w d e 4-(nodes w d e 2)^2) =
      (nodes w d e 3-nodes w d e 1*nodes w d e 2)^2 := by
  unfold nodes
  ring

theorem boundary_binary (h : Allowed f u v) (k : boundary f u v) : binary f u v := by
  rcases h.square.eq_or_lt with m|m
  · exact single_binary h m
  obtain ⟨w,d,e,g⟩ := build_nodes h
  have l := fourth_identity d e w
  have ⟨_,_,_,_,a,b,c,_⟩ := g
  rw [a,b,c,k] at l
  exact nodes_binary g (sub_left_inj.mp (mul_left_cancel₀ (sub_pos.mpr m).ne' l))

theorem all_pairs (h : Allowed f u v) :
    (∃ z, binary f u z) ∧ (∃ z, binary f z v) ∧ (∃ z, binary z u v) := by
  obtain ⟨a,m,n⟩ := fix_fu h
  obtain ⟨b,o,p⟩ := fix_fu h.swap
  obtain ⟨c,i,j⟩ := fix_uv h
  refine ⟨⟨a,boundary_binary m n⟩,⟨b,boundary_binary o.swap ?_⟩,⟨c,boundary_binary i j⟩⟩
  unfold boundary at p ⊢
  linarith only [p]

theorem minimal [DecidableEq ι] (ρ σ : Matrix ι ι ℂ)
    (p : ρ.PosSemidef) (q : σ.PosSemidef) (x : ρ.trace = 1) (y : σ.trace = 1) :
    (∃ z, binary (quantumAffinity ρ σ) (petz ρ σ (3/4)) z) ∧
    (∃ z, binary (quantumAffinity ρ σ) z (petz σ ρ (3/4))) ∧
    (∃ z, binary z (petz ρ σ (3/4)) (petz σ ρ (3/4))) :=
  all_pairs (necessary p q x y)

end
end Theory.OverlapDimension
