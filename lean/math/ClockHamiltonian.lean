import math.SchrodingerEvolution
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
  have law := group_law_of_TimeShift _ (compose D) shift
  have zero : interval D 0 0 = 1 := by simp [interval]
  have prob := ((FiniteReadings.stationary_iff _ law).mp panel).2.2
  obtain ⟨W,H,herm,cont,unit,group,acts,der⟩ := ContinuousLift.hamiltonian hc hn
    (fun t => operator (O N) (interval D 0 t)) (fun _ => allowed _ _)
    (by intro x _; rw [zero, map_one]; rfl)
    (by intro s t x _; rw [law, map_mul]; rfl) prob
  refine ⟨W,H,hc,herm,cont,unit,group,?_,der⟩
  intro a b x hx
  have move : interval D a b = interval D 0 (b - a) := by
    simpa only [add_neg_cancel, sub_eq_add_neg] using (shift a b (-a)).symm
  rw [move]
  exact acts _ _ hx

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
