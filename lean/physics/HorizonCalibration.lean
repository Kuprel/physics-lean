import math.HorizonCalibration
import physics.PhysicalConsequences

namespace Theory.HorizonCalibration
noncomputable section
open Set Filter Topology Axioms

section Spacelike
open PremiseLinks
variable {F L E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped NNReal

/-- The only link needed between the probability and propagation
experiments is that a controllable change in a remote expectation
would be recorded among the controlled influences. The bound uses
the same speed and frame for every operation and readout. -/
theorem commute (dt : F → L → ℝ) (dist : F → L → ℝ≥0)
    (forwardTime : A21 dt) (speedBound : A22 dt dist) :
    ∃ c : ℝ, 0 < c ∧ ∀ (i : F) (t r : ℝ), c * t < r →
      ∀ (U : E ≃ₗ[ℂ] E) (P : E →ₗ[ℂ] E),
      (∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) →
      (∀ ψ, inner ℂ (U ψ) (P (U ψ)) ≠ inner ℂ ψ (P ψ) →
        ∃ l, dt i l ≤ t ∧ r ≤ (dist i l : ℝ)) →
      NoSignal U P ∧ P ∘ₗ U.toLinearMap = U.toLinearMap ∘ₗ P := by
  obtain ⟨c,hc,cone⟩ := PhysicalConsequences.forward_cone dt dist forwardTime speedBound
  refine ⟨c,hc,?_⟩
  intro i t r sep U P unitary link
  have no : NoSignal U P := by
    intro ψ
    by_contra h
    obtain ⟨l,ht,hr⟩ := link ψ h
    exact sep.not_ge (hr.trans ((cone i l).trans (mul_le_mul_of_nonneg_left ht hc.le)))
  exact ⟨no,commute_of_noSignal U P unitary no⟩
end Spacelike
end
end Theory.HorizonCalibration
