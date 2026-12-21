import math.QuadraticCyclic
import math.BilocalComparison

/-!
# A cyclic dictionary with no preparation transitions

Use only the exponentials of Hermitian bilocal fields as observables.
One unitary matches them all. Vacuum and these observables already
determine the unitary uniquely. The source functionals below come
from the unbounded single-mode evolution.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies BilocalSource CyclicDictionary HamiltonianDictionary
open PacketFamily (state flow Stationary Act)

variable {I H K E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {t : ℂ} {x : I → H} {f : Prep I → K} {g : Prep I → E}

theorem Model.unique_dictionary (m : Model t x f) (n : Model t x g)
    {T : K ≃ₗᵢ[ℂ] E} (e : ∀ p, T (f p) = g p) :
    ∃! U : K ≃ₗᵢ[ℂ] E, Dictionary m.observe n.observe (f vac) (g vac) U := by
  have a : Dictionary m.observe n.observe (f vac) (g vac) T :=
    ⟨e vac,fun j => m.conjugate n e j.1 j.2⟩
  exact ⟨T,a,fun _ b => CyclicDictionary.unique m.cyclic b a⟩

variable {D : ℕ} {α : Act I} {i : I} (d : 0 < D)

theorem colour (d : 0 < D) : ‖(D:ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv,Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast d)

variable [CompleteSpace H]

include d in
theorem leftModel (x : I → H) : Model (D:ℂ)⁻¹ x (state (collective D x)) :=
  ⟨colour d,realize_space (realize_collective d x),PacketFamily.total _⟩

include d in
theorem rightModel (x : I → H) : Model (D:ℂ)⁻¹ x (state (boundary D x)) :=
  ⟨colour d,realize_space (realize_boundary d x),PacketFamily.total _⟩

theorem unique_dictionary (x : I → H) :
    ∃! U, Dictionary (leftModel d x).observe (rightModel d x).observe
      (state (collective D x) vac) (state (boundary D x) vac) U :=
  (leftModel d x).unique_dictionary (rightModel d x)
    (PacketFamily.unitary (matching D x)).choose_spec

set_option maxHeartbeats 550000 in
theorem dictionary (s : Stationary α x) (a : Mode α x i) :
    UnsolvedTargets.duality (state (collective D x) vac) (state (boundary D x) vac)
      (action (flow (stationary_collective D s))) (action (flow (stationary_boundary D s)))
      (leftModel d x).observe (rightModel d x).observe
      (leftAnswer d s a) (rightAnswer d s a) := by
  have e := (SingletFamilies.unitary D s).choose_spec.1
  exact ⟨_,e vac,PacketFamily.time (stationary_collective D s)
    (stationary_boundary D s) e,fun j => (leftModel d x).conjugate (rightModel d x)
    e j.1 j.2,equality d s a⟩

end
end Theory.QuadraticWords
