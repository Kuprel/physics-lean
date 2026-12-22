import math.ScalarBranches
import physics.ScalarMixing

/-!
# The admissible power-law branches of the coupled system

Normalizability in the Jacobi family leaves Δ=k or k+8. At k=2
the two indicial roots of the light field coincide. The chosen
Jacobi family has no logarithmic boundary term.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open AdSNormal

theorem polarization (k : ℝ) (c : Branch) :
    Mixed k (mass k c) (potentialPart c) (metricPart k c) := by
  cases c <;>
    simp only [Mixed,firstResidual,secondResidual,eigen,mass,potentialPart,metricPart,
      light,heavy] <;> push_cast <;> constructor <;> ring

variable {k : ℕ}

theorem admissible_spectrum (hk : 2 ≤ k) (l r : ℕ) (Δ : ℝ) :
    ((∃ B H, (B ≠ 0 ∨ H ≠ 0) ∧ Mixed k (Δ*(Δ-4)) B H) ∧
      Normalizable 4 (mode 4 l Δ r)) ↔ Δ = k ∨ Δ = k+8 := by
  rw [spectrum (by exact_mod_cast hk),or_and_right]
  change (_ = mass k .s ∧ _) ∨ (_ = mass k .t ∧ _) ↔ _
  rw [admissible hk,admissible hk]
  norm_num [offset]

end
end Theory.KaluzaKlein
