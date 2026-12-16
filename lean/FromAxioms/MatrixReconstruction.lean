import FromAxioms.SourceReconstruction
import FromAxioms.ChartDevices
import FromAxioms.PerfectReadout

/-!
# A single matrix laboratory family through the full reconstruction

This is a consistency theorem. All hypotheses are discharged on one
concrete example. The general implication from the operational rules
to quantum theory is Reconstruction.from_exact_data.
-/

namespace FromAxioms.MatrixReconstruction
open QuantumSystems QuantumCone QuantumOperations QuantumTheory MatrixLabs
open Reconstruction BitCoords
noncomputable section

theorem subspace : TestExtension.Subspaces (observed dynamics) := by
  rw [same_family]
  intro k hk x p hx hp hread hsum
  obtain ⟨j,h⟩ := PerfectReadout.all_measurements k hk x p hx hp hread hsum
  exact ⟨j,⟨h.faithful,h.face⟩,h.restrictTest,h.extend,h.restrict⟩

theorem reconstructed :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
    ∀ n, 1 ≤ n → Reconstructed (observed dynamics) n := by
  refine Reconstruction.from_exact_data (ρ := rotate) tomography labs blochChart
    ⟨model.compact,model.inside⟩ rotate_cont rotate_stable rotate_paths
    all_bit_tests one_level (fun m _ => quantumFace m) shared action
    (local_changes model.inside) dynamics subspace ?_ ?_ ?_ ?_
  · exact fun _ hk => ChartDevices.extend hk
  · exact fun _ hk => ChartDevices.paths hk
  · rw [same_family]
    intro _ hk J ho hj
    have w := ChartDevices.wiring hk J ho hj
    exact ⟨w.states,w.read,fun n hn => (w.circuits n hn).before,w.pair⟩
  · rw [same_family]
    exact fun n _ => DeviceExample.idle n

/-- The family in the conclusion still uses precisely the original
preparations, tests and unitary dynamics at every positive size. -/
theorem all_levels (n : ℕ) (hn : 1 ≤ n) : Reconstructed family n := by
  rw [← same_family]
  exact reconstructed.2 n hn

end
end FromAxioms.MatrixReconstruction
