import math.D3Weights

/-!
# Adjoint pairs in the integrated brane norm

The falling factorial in the downward rule exactly compensates
the change in factorial weight between configurations.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater CompletedFock
open scoped InnerProductSpace

variable {N : ℕ}

theorem adjoint (k : ℕ) (x y : Table N) :
    ⟪signal N (rise N k x),signal N y⟫_ℂ =
      ⟪signal N x,signal N (fall N k y)⟫_ℂ := by
  apply mul_right_cancel₀ (show ⟪embed (sea N),embed (sea N)⟫_ℂ ≠ 0 from
    mt inner_self_eq_zero.mp (sea_vector_ne N))
  rw [gram,gram,rise_formula,fall_formula,Slater.adjoint]

theorem test (y : Table N) :
    y ∈ constrained N ↔ ∀ x, ⟪signal N (rise N 1 x),signal N y⟫_ℂ = 0 := by
  simp_rw [adjoint]
  constructor
  · intro e x
    rw [show fall N 1 y = 0 from e,map_zero,inner_zero_right]
  intro h
  exact signal_injective ((inner_self_eq_zero.mp (h _)).trans (map_zero _).symm)

end
end Theory.Giant.Sea
