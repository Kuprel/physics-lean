import math.ClockRealization
import math.ClockBases

namespace Theory
noncomputable section
open Matrix ModelOperations KadisonWigner StateCount QuantumTheory Clock PartOnePremises
namespace FiniteData
variable {F : ℕ → System.{0}} (O : Family F) {N : ℕ}

/-- A time-translation invariant interval law with measurable probabilities
on a spanning panel has a continuous Hamiltonian implementation. -/
theorem hamiltonian_of_readings (hn : 1 ≤ N) (D : ℝ → (O N).changesˣ)
    (shift : TimeShift (interval D))
    (panel : FiniteReadings (O N) (fun t => operator (O N) (interval D 0 t)))
    (C : (F N).Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) (hc : Identifies (O N) C) :
    ∃ W H, Solution (O N) D C W H := by
  refine realize D hn hc ?_ (fun x _ e _ => panel.all x e)
  intro i j t e
  simp only [readings, shift _ _ i, shift _ _ j]

/-- Given a chart at one size, the scalar tests alone give the vector
equation for every initial state. No span hypothesis on the labels is
needed once the chart is available. -/
theorem equation_of_chart (hn : 1 ≤ N) (model : Reconstructed O N)
    (D : ℝ → (O N).changesˣ)
    (same : ∀ i j t e, readings D i t e = readings D j t e)
    (m : ∀ x ∈ (O N).states, ∀ e ∈ (O N).effects,
      Measurable fun t => e (operator (O N) (interval D 0 t) x)) :
    ∃ C W H, Solution (N := N) (O N) D C W H ∧
      ∀ ψ : Fin N → ℂ, ∀ t : ℝ,
        HasDerivAt (fun s => W s *ᵥ ψ) (-(Complex.I • (H *ᵥ (W t *ᵥ ψ)))) t := by
  obtain ⟨C, hc⟩ := model
  obtain ⟨W, H, sol⟩ := realize D hn hc same m
  exact ⟨C, W, H, sol, sol.state⟩

variable (hn : 1 ≤ N) (model : Reconstructed O N) (D : ℝ → (O N).changesˣ)
  (shift : TimeShift (interval D))
  (panel : FiniteReadings (O N) (fun t => operator (O N) (interval D 0 t)))
include hn model shift panel

/-- Only the chart of the system under consideration is needed. -/
theorem schrodinger_of_readings :
    ∃ C W H, Solution (N := N) (O N) D C W H := by
  obtain ⟨C,hc⟩ := model
  exact ⟨C,hamiltonian_of_readings O hn D shift panel C hc⟩

/-- Even discontinuously chosen representatives admit one phase
correction at each time giving the exact continuous evolution. -/
theorem rephase_of_readings :
    ∃ C W H, Solution (N := N) (O N) D C W H ∧
    ∀ U : ℝ → Matrix (Fin N) (Fin N) ℂ, (∀ t, (U t)ᴴ * U t = 1) →
      (∀ t, ∀ x ∈ (O N).states, C (operator (O N) (interval D 0 t) x) = conjN (U t) (C x)) →
      ∃ z : ℝ → ℂ, (∀ t, ‖z t‖ = 1) ∧ ∀ t, W t = z t • U t := by
  obtain ⟨C,W,H,s⟩ := schrodinger_of_readings O hn model D shift panel
  exact ⟨C,W,H,s,s.rephase hn⟩
end FiniteData
end
end Theory
