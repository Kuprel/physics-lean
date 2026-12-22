import math.DropletReconstruction
import math.SingletHamiltonian
import math.UnsolvedTargets

/-!
# Reconstruct the oscillator dictionary from its scalar responses

The general theorem does not use a rank. Here both hypotheses are
realized, and reconstruction is applied with a unit ball of tests.
-/
namespace ReconstructionChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.MatrixOscillator Theory.Droplet Theory.HamiltonianDictionary Theory.SpatialSource
open Set Filter Topology

variable {n m : ℕ} [NeZero n] [NeZero m] {S : Set (ℝ × Place)}

theorem local_iff (hs : IsOpen S) (hne : S.Nonempty) :
    Weak S (matrixResponse n) (particleResponse m) ↔
    UnsolvedTargets.duality (empty n) (filled m)
      (action (matrixFlow n)) (action (particleFlow m)) (matrixReading n) (particleReading m)
      (matrixResponse n) (particleResponse m) :=
  candidate_iff n (particle_sector m) hs hne

theorem realized (n : ℕ) [NeZero n] (S : Set (ℝ × Place)) :
    Weak S (matrixResponse n) (particleResponse n) := by
  intro g hg hk _
  exact (Eventually.of_forall fun _ => bulk_response n _).frequently

theorem recovery (n : ℕ) [NeZero n] :
    ∃! U : MatrixSpace n ≃ₗᵢ[ℂ] ParticleSpace n, U (empty n) = filled n ∧
      Conjugates (Stone.generator (matrixFlow n)) (Stone.generator (particleFlow n)) U ∧
      (∀ z x, U (plane n z x) = fermionPlane n z (U x)) ∧
      (∀ J : Current, ∀ x, U (ScatteringResponse.out (matrixFlow n) (planeSmear (plane n) J) x) =
        ScatteringResponse.out (particleFlow n) (smear J (particleBulk n)) (U x)) :=
  recover_model n (particle_sector n) (S := Metric.ball 0 1) Metric.isOpen_ball
    ⟨0,Metric.mem_ball_self zero_lt_one⟩ (realized n _)

#print axioms ScatteringResponse.ordered_out
#print axioms Tests.point
#print axioms Tests.words
#print axioms Weak.reconstruct
theorem via_energy {a b : ℝ} (hab : a < b) :
    Weak (Ioo a b ×ˢ univ) (matrixResponse n) (particleResponse m) ↔
      UnsolvedTargets.duality (empty n) (filled m)
        (action (matrixFlow n)) (action (particleFlow m)) (matrixReading n) (particleReading m)
        (matrixResponse n) (particleResponse m) := by
  rw [funext (matrix_functional n)]
  exact positive_source_iff (matrix_energy n) (particle_energy m) (fixed_empty n) (fixed_filled m)
    (matrixBulk_cont n) (particleBulk_cont m) (matrix_paired n) (particle_paired m)
    (matrix_sector n).total (particle_sector m).total hab

#print axioms source_iff
#print axioms TimeEdge.Positive.admissible
#print axioms positive_source_iff
#print axioms matrix_domain
#print axioms particle_domain
#print axioms via_energy
#print axioms TimeEdge.of_diagonal
#print axioms matrix_spectral
#print axioms particle_spectral
#print axioms KernelSector.local_iff
#print axioms recover_model
#print axioms local_iff
#print axioms recovery

end
end ReconstructionChecks
