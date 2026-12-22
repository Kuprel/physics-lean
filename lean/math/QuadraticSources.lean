import math.QuadraticDictionary
import math.QuadraticScattering

/-!
# A finite-rank dictionary with independent bilocal sources

The test set consists of exponentials of unbounded quadratic fields.
We allow every finite family of packet pairs with independent smooth
compactly supported complex profiles. Only their Hermitian combinations
enter the evolution. The free sectors are the closed preparation spans.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies HamiltonianDictionary
open PacketFamily (Act Stationary state flow flow_state)
open scoped InnerProductSpace

variable {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : ℕ} {x : I → H} {α : Act I} (d : 0 < D) (s : Stationary α x)

set_option maxHeartbeats 520000 in
theorem driven_dictionary :
    UnsolvedTargets.duality (state (collective D x) vac) (state (boundary D x) vac)
      (action (flow (stationary_collective D s))) (action (flow (stationary_boundary D s)))
      (leftModel d x).observe (rightModel d x).observe
      ((leftModel d x).response s) ((rightModel d x).response s) := by
  have e := (SingletFamilies.unitary D s).choose_spec.1
  refine ⟨_,e vac,PacketFamily.time (stationary_collective D s)
    (stationary_boundary D s) e,fun j => (leftModel d x).conjugate (rightModel d x)
    e j.1 j.2,?_⟩
  exact fun J => (leftModel d x).same_response (rightModel d x) s J e

theorem vacuum_response (J : Pulse I) (z : J.profile.val = 0) :
    (leftModel d x).response s J = 1 ∧ (rightModel d x).response s J = 1 :=
  ⟨(leftModel d x).normalized s J ((matching D x vac vac).trans (vacuum D x)) z,
    (rightModel d x).normalized s J (vacuum D x) z⟩

set_option maxHeartbeats 600000 in
theorem equivalence :
    ∃ U : PacketFamily.space (collective D x) ≃ₗᵢ[ℂ] PacketFamily.space (boundary D x),
      (∀ p, U (state (collective D x) p) = state (boundary D x) p) ∧
      Conjugates (Stone.generator (flow (stationary_collective D s)))
        (Stone.generator (flow (stationary_boundary D s))) U ∧
      (∀ J : Pulse I, ∀ a b y,
        U ((leftModel d x).propagator (J.path s) a b y) =
          (rightModel d x).propagator (J.path s) a b (U y)) ∧
      (∀ J : Pulse I, ∀ y, U ((leftModel d x).scatter s J y) =
        (rightModel d x).scatter s J (U y)) := by
  have e := (SingletFamilies.unitary D s).choose_spec.1
  exact ⟨_,e,(SingletFamilies.unitary D s).choose_spec.2.1,fun J => (leftModel d x).transport (rightModel d x) (J.path s) e,
    fun J => (leftModel d x).scattering (rightModel d x) s J e⟩

end
end Theory.QuadraticWords
