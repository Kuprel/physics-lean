import FromAxioms.ChartDevices
import FromAxioms.PerfectReadout

/-!
# A single matrix laboratory family through the full reconstruction

This is a consistency theorem. All hypotheses are discharged on one
concrete example. The general implication from the operational rules
to quantum theory is Reconstruction.quantum_theory.
-/

namespace FromAxioms.MatrixReconstruction
open QuantumSystems QuantumCone QuantumOperations QuantumTheory MatrixLabs
open Reconstruction BitCoords
noncomputable section

theorem subspace : OmitOutcome.A3 (observed dynamics) := by
  rw [same_family]
  exact PerfectReadout.all_measurements

theorem reconstructed :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
    ∀ n, 1 ≤ n → Reconstructed (observed dynamics) n := by
  refine Reconstruction.quantum_theory (ρ := rotate) tomography labs blochChart
    ⟨model.compact,model.inside⟩ model.convex rotate_cont rotate_stable rotate_paths
    all_bit_tests one_level (fun m _ => quantumFace m) shared action
    (local_changes model.inside) dynamics subspace ?_ ?_ ?_
  · exact fun _ hk => ChartDevices.extend hk
  · exact fun _ hk => ChartDevices.paths hk
  · rw [same_family]
    exact fun _ hk => ChartDevices.wiring hk

/-- The family in the conclusion still uses precisely the original
preparations, tests and unitary dynamics at every positive size. -/
theorem all_levels (n : ℕ) (hn : 1 ≤ n) : Reconstructed family n := by
  rw [← same_family]
  exact reconstructed.2 n hn

end
end FromAxioms.MatrixReconstruction
