import physics.MatrixReconstructionInputs
import physics.SchrodingerEvolution
import physics.LaboratoryDevices

set_option autoImplicit false

/-!
# Clocks and joint measurements in the normalized matrix laboratory

Use the matrix preparations, tests and control family for both applications.
The clock is the continuous unit-speed rotation of a qubit. The singlet
is identified in the product coordinates chosen by the reconstruction.
-/
namespace Theory.MatrixNormalized
noncomputable section
open Matrix QuantumCone QuantumOperations QuantumTheory Reconstruction Axioms
open FiniteData StateCount Composite

/-- Apply P11 to a rotating qubit. The initial state can be arbitrary. -/
theorem rotating_clock :
    ∃ C W H, Clock.Solution (N := 2) (family 2) (QubitClock.path id) C W H ∧
      ∀ ψ : Fin 2 → ℂ, ∀ t : ℝ,
        HasDerivAt (fun s => W s *ᵥ ψ) (-(Complex.I • (H *ᵥ (W t *ᵥ ψ)))) t := by
  obtain ⟨_,_,⟨D⟩⟩ := normalized
  exact D.schrodinger_equation (closed (by decide)) before (cells D)
    (closed (by decide)) bitMotion pairMotion MatrixControlPaths.bit.2.2 (slots D)
    omissions NestedOmissions.quantum (by decide) (QubitClock.path id)
    (QubitClock.stationary (LinearMap.id : ℝ →ₗ[ℚ] ℝ))
    (fun x hx e he => (QubitClock.regular continuous_id x hx e he).measurable)

theorem experiments :
    ∃ E : Experiments.{0} quantumSystem (family 2).changesˣ (family 4).changesˣ,
      observed E.m.D = family := by
  obtain ⟨n,p,⟨D⟩⟩ := normalized
  exact experiments_of_reversible_pair family data D.weighted D.marginals D.ports
    D.frequencies D.determined p D.comparison_laws.1 D.comparison_laws.2
    (ClosedControls.devices.inverse (closed (by decide)) D.weighted D.determined)
    before (cells D) (closed (by decide)) bitMotion pairMotion MatrixControlPaths.bit.2.2
    (slots D) ((TestExtension.embeddings_iff family NestedOmissions.quantum).mp omissions)
    NestedOmissions.quantum

/-- Apply P14 at every visibility, including the singlet at visibility one. -/
theorem chsh :
    ∃ E : Experiments.{0} quantumSystem (family 2).changesˣ (family 4).changesˣ,
      observed E.m.D = family ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ x ∈ (family 4).states,
        let Y := OperationalEntropy.label (finProdFinEquiv (m := 2) (n := 2))
          (OperationalEntropy.matrixChart E (show 1 ≤ 4 by decide) x)
        Y = NoisyBell.state t ∧ IsGreatest (BinaryCHSH.scores Y) (max 2 (2 * √2 * t)) ∧
          ((∃ s ∈ BinaryCHSH.scores Y, 2 < s) ↔ 1 / √2 < t) := by
  obtain ⟨E,same⟩ := experiments
  refine ⟨E,same,fun t lo hi => ?_⟩
  obtain ⟨x,hx,result⟩ := (LaboratoryDevices.chsh_optimum.{0,0,0,0,0,0} E).2 t lo hi
  rw [same] at hx
  exact ⟨x,hx,result⟩

end
end Theory.MatrixNormalized
