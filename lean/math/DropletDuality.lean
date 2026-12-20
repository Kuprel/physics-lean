import math.DropletSource
import math.QuantumDroplet
import math.SpatialScattering

/-!
# A finite-rank source dictionary for the quantum droplet

The matrix drive integrates the induced current against the matrix
occupations on the plane. The particle drive integrates the original
source against the fermionic upper-half-space field. They agree after
unitary transport on all states. Neither side is the full string theory
or the full four-dimensional gauge theory.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MatrixOscillator SpatialSource ScatteringResponse HamiltonianDictionary
open scoped InnerProductSpace

abbrev Current := Source Place
variable (n : ℕ) [NeZero n]

def matrixResponse (J : Current) :=
  response (matrixFlow n) (planeSmear (plane n) J) (empty n)

def particleResponse (n : ℕ) (J : Current) :=
  functional (particleFlow n) (particleBulk n) (filled n) J

theorem plane_transfer (J : Current) : planeSmear (plane n) J = smear J (matrixBulk n) :=
  funext fun t => transfer J t (plane_cont n) (plane_bound n)

theorem matrix_functional (J : Current) :
    matrixResponse n J = functional (matrixFlow n) (matrixBulk n) (empty n) J := by
  rw [matrixResponse, plane_transfer]; rfl

theorem bulk_out (J : Current) (v : MatrixSpace n) :
    unitary n (out (matrixFlow n) (planeSmear (plane n) J) v) =
      out (particleFlow n) (smear J (particleBulk n)) (unitary n v) := by
  rw [plane_transfer]
  exact out_map J (matrixBulk_cont n) (particleBulk_cont n) (unitary n) time (bulk_match n) v

theorem bulk_response (J : Current) : matrixResponse n J = particleResponse n J := by
  rw [matrix_functional, particleResponse, ← vacuum_map]
  exact functional_map J (matrixBulk_cont n) (particleBulk_cont n) (unitary n) time
    (bulk_match n) (empty n)

theorem bulk_normalized :
    matrixResponse n (silent Place) = 1 ∧ particleResponse n (silent Place) = 1 := by
  rw [bulk_response, particleResponse]
  exact and_self_iff.mpr (SpatialSource.normalized _ _ (norm_filled n))

theorem droplet_duality :
    CyclicDictionary.Duality (empty n) (filled n) (action (matrixFlow n)) (action (particleFlow n))
      (fun p x => matrixBulk n p x) (fun p x => particleBulk n p x)
      (matrixResponse n) (particleResponse n) :=
  ⟨unitary n, vacuum_map n, time, bulk_match n, bulk_response n⟩

theorem plane_duality :
    CyclicDictionary.Duality (empty n) (filled n) (action (matrixFlow n)) (action (particleFlow n))
      (fun z x => plane n z x) (fun z x => fermionPlane n z x)
      (functional (matrixFlow n) (plane n) (empty n))
      (functional (particleFlow n) (fermionPlane n) (filled n)) := by
  refine ⟨unitary n, vacuum_map n, time, plane_match n, fun J => ?_⟩
  rw [← vacuum_map]
  exact functional_map J (plane_cont n) (fermionPlane_cont n) (unitary n) time
    (plane_match n) (empty n)

end
end Theory.Droplet
