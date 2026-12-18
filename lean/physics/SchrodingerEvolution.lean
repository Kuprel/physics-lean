import physics.NormalizedReconstruction
import math.ClockHamiltonian
import physics.FiniteClock

namespace Theory
noncomputable section
open Matrix ModelOperations KadisonWigner StateCount QuantumTheory Axioms
open Clock

namespace FiniteData
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)

/-- Apply the lift in the given coordinates. The probability law is
derived from A1, A11 and the separate clock inputs A22 and A25. -/
theorem solve_clock {N : ℕ} (hn : 1 ≤ N) (base : WeightedPreparations O d) (tomography : WeightedTomography O d)
    (D : ℝ → (O N).changesˣ) (stationary : A22 (readings D))
    (measurable : A25.readings (O N) (fun t => operator (O N) (interval D 0 t)))
    (C : (F N).Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) (hc : Identifies (O N) C) :
    ∃ W H, Solution (O N) D C W H := by
  exact hamiltonian_of_readings O hn D (clock_shift O d base tomography D stationary)
    (A25.finite_of_readings (base.spans N) (Apart.span_tests _ (tomography.1 N)) measurable) C hc

variable (base : WeightedPreparations O d) (tomography : WeightedTomography O d)
    {N : ℕ} (hn : 1 ≤ N) (model : Reconstructed O N) (D : ℝ → (O N).changesˣ)
    (stationary : A22 (readings D))
    (measurable : A25.readings (O N) (fun t => operator (O N) (interval D 0 t)))
include base tomography hn model stationary measurable

/-- Apply the derived finite model to a single isolated clock. -/
theorem schrodinger_evolution :
    ∃ C W H, Solution (N := N) (O N) D C W H := by
  obtain ⟨C,hc⟩ := model
  exact ⟨C,solve_clock O d hn base tomography D stationary measurable C hc⟩

/-- Even discontinuously chosen representatives admit one phase
correction at each time giving the exact continuous evolution. -/
theorem continuous_unitary_lift :
    ∃ C W H, Solution (N := N) (O N) D C W H ∧
    ∀ U : ℝ → Matrix (Fin N) (Fin N) ℂ, (∀ t, (U t)ᴴ * U t = 1) →
      (∀ t, ∀ x ∈ (O N).states, C (operator (O N) (interval D 0 t) x) = conjN (U t) (C x)) →
      ∃ z : ℝ → ℂ, (∀ t, ‖z t‖ = 1) ∧ ∀ t, W t = z t • U t := by
  obtain ⟨C,W,H,s⟩ := schrodinger_evolution O d base tomography hn model D stationary measurable
  exact ⟨C,W,H,s,s.rephase hn⟩
end FiniteData

open Laboratory Reconstruction ManyTables
namespace FiniteData.Normalized

variable {F : ℕ → System.{0}} {O : Family F} {d : FiniteData F}
  {n : ℕ} {p : Fin n → (O 2).effects} (D : Normalized O d p)

local notation "D₀" => devices O d D.weighted D.marginals D.ports D.frequencies D.determined
local notation "L₀" => labs O d D.weighted D.marginals D.ports D.frequencies D.determined
local notation "E₀" => comparison O d D.weighted D.marginals D.ports D.frequencies D.determined

/-- From the normalized experiments and the two clock laws, obtain a
single Hermitian Hamiltonian for every initial vector at the selected size.
The laboratory chart, propagator and Hamiltonian are all conclusions. -/
theorem schrodinger_equation
    (pairClosed : ClosedControls.devices (O 4)) (sequence : ∀ n, 1 ≤ n → A2 (O (ManyTables.size n)))
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A3 (O (k*2)) (JointOutcomes.table L₀ hk (by decide) e f))
    (grouping : ∀ k, 1 ≤ k → ∀ Q : CompleteReadouts.Complete (O k) k,
      Axioms.A3 (O k) Q.readings)
    (bitClosed : ClosedControls.devices (O 2))
    (bitMotion : BitTransport O)
    (pairMotion : PairTransport O d)
    (complete : BitCompleteness (O 2)) (idle : IdleExtensions (tables L₀) O)
    (spectators : RegisterAction O d)
    (omissions : TestExtension.Embeddings O) (nested : A21.finite O)
    {N : ℕ} (hn : 1 ≤ N) (paths : ℝ → (O N).changesˣ)
    (stationary : A22 (readings paths))
    (measurable : A25.readings (O N) (fun t => operator (O N) (interval paths 0 t))) :
    ∃ C W H, Solution (N := N) (O N) paths C W H ∧
      ∀ ψ : Fin N → ℂ, ∀ t : ℝ,
        HasDerivAt (fun s => W s *ᵥ ψ) (-(Complex.I • (H *ᵥ (W t *ᵥ ψ)))) t := by
  have model := (finite_quantum_reconstruction D pairClosed sequence cells grouping
    bitClosed bitMotion pairMotion complete idle spectators omissions nested).2 N hn
  obtain ⟨C,W,H,law⟩ := schrodinger_evolution O d D.weighted D.determined hn
    model paths stationary measurable
  exact ⟨C,W,H,law,law.state⟩

end FiniteData.Normalized
end
end Theory
