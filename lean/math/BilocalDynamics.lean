import math.BilocalOperators

/-!
# One unitary for finite-colour bilocal dynamics

The unitary acts on the generated sectors and intertwines the
creation and annihilation operators as closed graphs. The same map
matches the vacuum, Hamiltonian, all packet time translations, and
the smooth finite drives built from preparation transitions.
-/
namespace Theory.PairRemoval
noncomputable section
set_option autoImplicit false
open SingletFamilies PacketFamily HamiltonianDictionary

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : ℕ} {x : I → H} {α : Act I}

theorem all_pairs (d : 0 < D) {T : space (collective D x) ≃ₗᵢ[ℂ] space (boundary D x)}
    (e : ∀ p, T (state (collective D x) p) = state (boundary D x) p) (z : Fin 2 → I) :
    Intertwines (D:ℂ)⁻¹ x (state (collective D x)) (state (boundary D x)) T z :=
  transport_pair (total _) (realize_space (realize_collective d x))
    (total _) (realize_space (realize_boundary d x)) e z

set_option maxHeartbeats 550000 in
theorem dynamics (d : 0 < D) (s : Stationary α x) :
    ∃ T : space (collective D x) ≃ₗᵢ[ℂ] space (boundary D x),
      T (state (collective D x) vac) = state (boundary D x) vac ∧
      (∀ p, T (state (collective D x) p) = state (boundary D x) p) ∧
      (∀ t y, T ((flow (stationary_collective D s)).U t y) =
        (flow (stationary_boundary D s)).U t (T y)) ∧
      Conjugates (Stone.generator (flow (stationary_collective D s)))
        (Stone.generator (flow (stationary_boundary D s))) T ∧
      (∀ p, ∀ J : Pulse (Prep I), amplitude (stationary_collective D s) p J =
        amplitude (stationary_boundary D s) p J) ∧
      ∀ z, Intertwines (D:ℂ)⁻¹ x (state (collective D x)) (state (boundary D x)) T z := by
  let T := (SingletFamilies.unitary D s).choose
  have a := (SingletFamilies.unitary D s).choose_spec
  exact ⟨T,a.1 vac,a.1,PacketFamily.time (stationary_collective D s)
    (stationary_boundary D s) a.1,a.2.1,a.2.2,all_pairs d a.1⟩

end
end Theory.PairRemoval
