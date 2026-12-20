import math.EmbeddedGenerator
import math.SingletPositiveEnergy
import math.GeneratorEdge

/-!
# The generator domains and the energy inequalities of both sectors

The occupation formulas hold on the full derivative domains.
Only the exchange condition enters the lower bound after subtracting
the filled ground energy.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open ClosedImage TimeEdge DiagonalEnergy

variable (n : ℕ)

theorem matrix_domain (x : MatrixSpace n) :
    x ∈ (Stone.generator (matrixFlow n)).domain ↔
    Memℓp (fun j => (spectrum (Entry n) 0 j : ℂ) * x.val j) 2 :=
  domain_iff_energy (F := matrixFlow n) (spectrum (Entry n) 0) (space (matrixIn n)).subtypeₗᵢ
    (fun _ _ => rfl) x

theorem particle_domain (x : ParticleSpace n) :
    x ∈ (Stone.generator (particleFlow n)).domain ↔
    Memℓp (fun j => (spectrum (Fin n) (ground n) j : ℂ) * x.val j) 2 :=
  domain_iff_energy (F := particleFlow n) (spectrum (Fin n) (ground n))
    (space (particleIn n)).subtypeₗᵢ (fun _ _ => rfl) x

theorem matrix_energy : Positive (matrixFlow n) := by
  apply positive_of_support (spectrum (Entry n) 0) (space (matrixIn n)).subtypeₗᵢ (fun _ _ => rfl)
  intro _ j _
  simp [spectrum]

theorem particle_energy : Positive (particleFlow n) := by
  apply positive_of_support (spectrum (Fin n) (ground n)) (space (particleIn n)).subtypeₗᵢ
    (fun _ _ => rfl)
  intro x j hj
  have d : ground n ≤ j.degree := le_of_not_gt fun h => hj (below_sea x h)
  exact sub_nonneg.mpr (Nat.cast_le.mpr d)

end
end Theory.MatrixOscillator
