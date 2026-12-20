import math.TraceFromInterior
import math.DriveStrong

/-!
# Every compact drive from the scalar field

At a finite height the source couples to the blocks of the measured
graphs. The output vectors converge for every initial state, even
when the source has large norm or the drive is not self-adjoint.
-/
namespace Theory.FiniteHolography
noncomputable section
set_option autoImplicit false
open MatrixOscillator Filter Topology SchrodingerMath.Series

variable {n : ℕ} [NeZero n] {D : Data n}

theorem Reads.driven (h : Reads D) (J : Current n) (s t : ℝ) (x : MatrixSpace n) :
    Tendsto (fun y =>
      solution (CompactDrive.drive (particleFlow n) (observed D y) J) s (unitary n x) t) atTop
      (𝓝 (unitary n (solution (CompactDrive.drive (matrixFlow n)
        (MatrixOscillator.probes matrixState) J) s x t))) := by
  have e := CompactDrive.drive_map (A := MatrixOscillator.probes matrixState)
    (B := MatrixOscillator.probes particleState) J (unitary n) time (dictionary n).2
  rw [solution_map (unitary n) (CompactDrive.regular _ _ _) e]
  exact CompactDrive.vector_strong (particleFlow n) J (contraction D)
    (B := MatrixOscillator.probes particleState) h.probes _ _ _

theorem Reads.source_limit (h : Reads D) (J : Current n) :
    Tendsto (response D J) atTop (𝓝 (matrixZ J)) := by
  rw [source_match]
  exact CompactDrive.functional_strong (particleFlow n) J (contraction D)
    (B := MatrixOscillator.probes particleState) h.probes (filled n)

theorem Reads.source_eq (h : Reads D) (J : Current n) : bulkZ D J = matrixZ J :=
  (h.source_limit J).limUnder_eq

theorem Reads.normalized (h : Reads D) :
    bulkZ D (CompactDrive.silent _) = 1 :=
  (h.source_eq _).trans (zero_current n).1

end
end Theory.FiniteHolography
