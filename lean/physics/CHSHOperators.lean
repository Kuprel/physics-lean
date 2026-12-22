import math.CHSHOperators
import physics.CHSHCertification

/-!
# From self-adjoint involutions to the CHSH extraction
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H]
open ContinuousLinearMap

variable {P Q R S : H →L[ℂ] H}

theorem certify {v : H} {δ : ℝ} (h : IsCHSHTuple P Q R S) (hv : ‖v‖ = 1)
    (hq : 2*√2 - (⟪v,(P*R + P*S + Q*R - Q*S) v⟫_ℂ).re ≤ δ) :
    ∃ u, Certified (alice h) (bob h) v u (bound δ) := by
  rw [← expectation h] at hq
  obtain ⟨u,_,z⟩ := robust (separated h) hv hq
  exact ⟨u,z⟩

end
end Theory.Rigidity
