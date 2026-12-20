import math.KernelDictionary
import math.SingletPositiveEnergy
import math.BulkCyclicity
import math.DropletDuality

/-!
# Reconstruction against a candidate model

The second system need not be taken from a list of ranks. Weak agreement
on one open patch determines the plane fields and the whole Hamiltonian
graph. The matrix amplitude uses the induced plane source.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MatrixOscillator SpatialSource HamiltonianDictionary CyclicDictionary
open ScatteringResponse Set

variable (n : ℕ) [NeZero n]

theorem matrix_sector : KernelSector (matrixFlow n) (plane n) (empty n) where
  cont := plane_cont n
  norm := plane_bound n
  positive _ := (matrix_valid n _).positive
  spectral := matrix_spectral n
  fixed := fixed_empty n
  total := total_of_observables _ (bulk_total n)

theorem particle_sector : KernelSector (particleFlow n) (fermionPlane n) (filled n) where
  cont := fermionPlane_cont n
  norm _ := (particle_valid n _).contraction
  positive _ := (particle_valid n _).positive
  spectral := particle_spectral n
  fixed := fixed_filled n
  total := total_of_observables _ (fermion_total n)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : Stone.Flow K} {B : ℂ → K →L[ℂ] K} {w : K} {S : Set (ℝ × Place)}

theorem recover_model (k : KernelSector G B w) (hs : IsOpen S) (hne : S.Nonempty)
    (e : Weak S (matrixResponse n) (functional G (upper B) w)) :
    ∃! U : MatrixSpace n ≃ₗᵢ[ℂ] K, U (empty n) = w ∧
      Conjugates (Stone.generator (matrixFlow n)) (Stone.generator G) U ∧
      (∀ z x, U (plane n z x) = B z (U x)) ∧
      (∀ J : Current, ∀ x, U (out (matrixFlow n) (planeSmear (plane n) J) x) =
        out G (smear J (upper B)) (U x)) := by
  rw [funext (matrix_functional n)] at e
  obtain ⟨U,⟨hv,ht,hm⟩,hu⟩ := (matrix_sector n).from_patch k hs hne e
  refine ⟨U,⟨hv,HamiltonianDictionary.transport ht,hm,fun J x => ?_⟩,?_⟩
  · rw [plane_transfer]
    exact out_map J (matrixBulk_cont n) (upper_cont k.cont k.norm) U ht
      ((matrix_sector n).global_map k hm) x
  · rintro L ⟨lv,lt,lo,_⟩
    exact hu L ⟨lv,iff_generator.mpr lt,lo⟩

theorem candidate_iff (k : KernelSector G B w) (hs : IsOpen S) (hne : S.Nonempty) :
    Weak S (matrixResponse n) (functional G (upper B) w) ↔
      Duality (empty n) w (action (matrixFlow n)) (action G)
        (matrixReading n) (observe (upper B) id) (matrixResponse n) (functional G (upper B) w) := by
  rw [funext (matrix_functional n)]
  exact (matrix_sector n).local_iff k hs hne

end
end Theory.Droplet
