import FromAxioms.WordEvolution
import FromAxioms.StoneCore

/-!
# The sum of one-particle energies

Each term differentiates one slot. A slot can carry an arbitrary vector
from the one-particle Hamiltonian's domain. In particular, the calculation
requires no basis of energy eigenvectors.
-/

namespace FromAxioms.WordEnergy
noncomputable section
open DiagonalEnergy ExchangeSpace FockSlices WordTensor WordEvolution Stone Complex
open scoped InnerProductSpace

variable {M : Type*} (F : Flow (Space M))

abbrev Words := List (generator F).domain

def state (l : Words F) : Full M := tensor (l.map Subtype.val)

/-- The empty sum is zero. The recursion separates the first slot from the tail. -/
def energy : Words F → Full M
  | [] => 0
  | u::l => bilinear (generator F u) (state F l) + bilinear u.val (energy l)

theorem complete : CyclicIsometry.Total (state F) := by
  have hd : DenseRange ((↑) : (generator F).domain → Space M) := by
    rw [DenseRange, Subtype.range_coe]
    exact dense F
  intro x hx
  apply total M
  intro l
  induction l generalizing x with
  | nil => exact hx []
  | cons u l ih =>
    rw [tensor]
    change ⟪bilinear u (tensor l),x⟫_ℂ = 0
    refine hd.induction_on u (isClosed_eq
      ((bilinear.continuous.clm_apply continuous_const).inner continuous_const) continuous_const) ?_
    intro a
    rw [show bilinear a.val (tensor l) = extend a.val (tensor l) from rfl, ← reduce_right]
    apply ih
    intro r
    rw [reduce_right]
    exact hx (a::r)

theorem stable (l : Words F) (t : ℝ) :
    ∃ r, state F r = (flow F).U t (state F l) := by
  refine ⟨l.map (fun x => ⟨F.U t x.val, invariant F x t⟩), ?_⟩
  unfold state
  rw [action, List.map_map, List.map_map]
  rfl

theorem derivative (l : Words F) :
    HasDerivAt (fun t => (flow F).U t (state F l)) (-I • energy F l) 0 := by
  induction l with
  | nil =>
    simp only [state, action, List.map_nil, energy, smul_zero]
    exact hasDerivAt_const _ _
  | cons u l ih =>
    have h := ((bilinear (M := M)).bilinearRestrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      0 (at_zero F u)
    have k := h.clm_apply ih
    change HasDerivAt (fun t => bilinear (F.U t u.val) ((flow F).U t (state F l)))
      (bilinear (-I • generator F u) ((flow F).U 0 (state F l)) +
        bilinear (F.U 0 u.val) (-I • energy F l)) 0 at k
    rw [(flow F).zero, F.zero, map_smul, smul_apply, map_smul,
      ← smul_add] at k
    rw [energy]
    simp only [state, action] at k ⊢
    simp only [List.map_cons, tensor]
    exact k

theorem graph :
    (Submodule.span ℂ (Set.range fun l => (state F l, energy F l))).topologicalClosure =
      (generator (flow F)).graph :=
  StoneCore.graph_closed_span (flow F) _ _ (complete F) (derivative F) (stable F)

end
end FromAxioms.WordEnergy
