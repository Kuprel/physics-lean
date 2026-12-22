import math.DropletCalibration
import math.UnsolvedTargets

/-!
# Tests for the bounded quantum droplet dictionary

The U23 predicate is instantiated with the two oscillator models.
These checks also exercise a nonconstant source and the exclusion
bound on the vector error at the center of the disk.
-/
namespace QuantumDropletChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.Droplet Theory.MatrixOscillator Theory.HamiltonianDictionary
open Filter Topology

theorem oscillator_test (n : ℕ) [NeZero n] :
    UnsolvedTargets.duality (empty n) (filled n) (action (matrixFlow n)) (action (particleFlow n))
      (fun p x => matrixBulk n p x) (fun p x => particleBulk n p x)
      (matrixResponse n) (particleResponse n) := droplet_duality n

theorem center (n : ℕ) [NeZero n] : plane n 0 (empty n) = empty n := by
  have h := plane_error n 0
  simp [scaled_zero (NeZero.ne n), diskValue, black] at h
  exact Subtype.ext (sub_eq_zero.mp h)

example : classical (0,0) = 1/2 := by
  rw [classical_exact]
  norm_num [delta]

example : Tendsto (fun m => particleResponse (m+1) (calibrated (-Real.pi))) atTop (𝓝 (-1)) :=
  sign_test.congr fun m => bulk_response (m+1) _

example (n : ℕ) [NeZero n] :
    matrixResponse n (SpatialSource.silent _) = 1 := (bulk_normalized n).1

#print axioms symbol_match
#print axioms occupation_match
#print axioms matrixBulk_positive
#print axioms plane_factorization
#print axioms bulk_factorization
#print axioms transfer
#print axioms bulk_out
#print axioms oscillator_test
#print axioms generating_limit
#print axioms sign_test
#print axioms center

end
end QuantumDropletChecks
