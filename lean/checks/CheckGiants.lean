import math.D3Center
import math.D3Stability
import math.UnsolvedTargets

/-!
# Finite-rank tests of the symmetric brane dictionary
-/
namespace GiantChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.Giant MatrixOscillator MatrixOscillator.TraceBasis
open EnergyMultiplicities Real
open scoped Classical

theorem compare (n : ℕ) :
    UnsolvedTargets.duality (vacuum (scalarPartner (N := n+2))) (empty (n+2))
      (HamiltonianDictionary.action (clock (n+2))) (HamiltonianDictionary.action (matrixFlow (n+2)))
      (fun i => transition (elementary (n+2)) i) (fun i => transition (oneTrace (n+2)) i)
      (source (n+2)) (traceZ (n+2)) :=
  dictionary (n+2)

theorem all_positive (n : ℕ) (U : Positive (n+2) →ₗᵢ[ℂ] MatrixSpace (n+2)) :
    ∃ x : Positive (n+2), ‖x‖ = 1 ∧ ∃ t ∈ Set.Icc (0:ℝ) (2*π),
      ‖U ((evolution positiveCharge).U t x) - (matrixFlow (n+2)).U t (U x)‖ ^ 2 = 2 :=
  ⟨single (dipole (n+2)) (show positiveCharge (dipole (n+2)) by exact Nat.zero_lt_one),
    BosonLevels.orthonormal.1 _,charge_one_error _ _ rfl U⟩

theorem necessity {N : ℕ} [NeZero N] (P : Slot N → Prop) :
    (∃ U : States P ≃ₗᵢ[ℂ] MatrixSpace N, U (vacuum P) = empty N ∧
      ∀ t x, U ((evolution P).U t x) = (matrixFlow N).U t (U x)) ↔
    ∀ j, P j ↔ 2 ≤ j.val := by
  rw [classification,funext_iff]
  exact forall_congr' fun j => by rw [eq_iff_iff,partner_iff]

theorem stable {n p m : ℕ} (d : p < (m+1)*2) {x : Matched (n+2)}
    (hx : x ∈ level (clock (n+2)) p) : truncate partner_zero m x = x :=
  exact_below partner_zero m (fun j => (partner_iff j).mp) d hx

theorem sharp (n m : ℕ) :
    ∃ x ∈ level (clock (n+2)) (↑((m+1)*2 : ℕ) : ℝ),
      ‖x‖ = 1 ∧ truncate partner_zero m x = 0 :=
  first_missing partner_zero m (⟨2,by omega⟩ : Slot (n+2)) ((partner_iff _).mpr le_rfl)

#print axioms symmetric_basis
#print axioms selection
#print axioms hilbert
#print axioms physical_inner
#print axioms motion
#print axioms value_one
#print axioms compare
#print axioms all_positive
#print axioms missing_error
#print axioms necessity
#print axioms regulated_time
#print axioms truncate_limit
#print axioms stable
#print axioms sharp
#print axioms factor_time
#print axioms factor_range

end
end GiantChecks
