import math.D3Constraint
import math.D3Adjoint

/-!
# Completion cannot restore a forbidden finite diagram

Every state in the closed sector is orthogonal to the unit rises.
For finite superpositions these continuous tests detect the whole
constraint. In particular every nonempty basis vector remains
outside the completed sector.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Classical
variable {N : ℕ}

abbrev sector (N : ℕ) :=
  ClosedImage.space (V := ↥(constrained N)) (H := ↥(Waves N)) (inside N)

theorem continuous_test {y : Waves N} (h : y ∈ sector N) (x : Table N) :
    ⟪signal N (rise N 1 x),y⟫_ℂ = 0 := by
  have sub : closure (LinearMap.range (inside N) : Set (Waves N)) ⊆
      {z | ⟪signal N (rise N 1 x),z⟫_ℂ = 0} :=
    closure_minimal (by
      rintro _ ⟨w,rfl⟩
      exact (test w.val).mp w.property x)
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  exact sub h

theorem exact_on_finite (x : Table N) : signal N x ∈ sector N ↔ x ∈ constrained N := by
  refine ⟨fun h => (test x).mpr (continuous_test h),fun h => ?_⟩
  exact (LinearMap.range (inside N)).le_topologicalClosure ⟨⟨x,h⟩,rfl⟩

theorem basis_test (a : Diagram N) :
    BosonLevels.basis a ∈ sector N ↔ a = zeroIndex positiveCharge := by
  rw [← ket_constraint,← exact_on_finite,signal_ket]
  exact ((sector N).smul_mem_iff (magnitude_ne a)).symm

end
end Theory.Giant.Sea
