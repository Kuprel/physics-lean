import math.PhotonCovariance
import math.SharpMass

/-!
# Continuity at a fixed photon momentum

The transformed amplitude can be evaluated by moving the momentum back,
multiplying by the two spinor factors and restoring the translation
phase. All three operations are continuous in the spacetime motion.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open SpinFrame SpinPoincare MaxwellModes Matrix PhotonField
open scoped ComplexConjugate

theorem shift_continuous : Continuous (fun g : Lifted => g.shift) :=
  continuous_fst.comp (coordinates spinFrames).continuous

theorem linear_continuous : Continuous (fun g : Lifted => g.linear) :=
  continuous_snd.comp (coordinates spinFrames).continuous

theorem spin_continuous (b : Bool) : Continuous (fun g : Lifted => spin g b) := by
  have c : Continuous (fun g : Lifted => mat g.linear) :=
    SpinTopology.continuous_mat.comp linear_continuous
  cases b
  · apply _root_.continuous_matrix
    intro i j
    exact ((c.matrix_elem i j).star)
  · exact c

theorem matrix_continuous (f : Test) (b : Bool) : Continuous (testMatrix f b) := by
  apply _root_.continuous_matrix
  intro i j
  exact (spectrum (f b i j)).continuous.comp frequency_continuous

theorem moving_continuous (q : Four) : Continuous (fun g : Lifted => frameMap g q) :=
  (SpinTopology.continuous_matrix.comp linear_continuous).matrix_mulVec continuous_const

theorem pulled_matrix (g : Lifted) (f : Test) (b : Bool) (q : Four) :
    testMatrix (testAction g f) b q =
      character q g.shift • ((spin g⁻¹ b)ᵀ * testMatrix f b (frameMap g⁻¹ q) * spin g⁻¹ b) := by
  have h : frameMap g (frameMap g⁻¹ q) = q := SharpMass.move_cancel g.linear q
  simpa only [h] using transform_matrix g f b (frameMap g⁻¹ q)

theorem changed_continuous (f : Test) (b : Bool) (q : Four) :
    Continuous (fun g : Lifted => testMatrix (testAction g f) b q) := by
  simp_rw [pulled_matrix]
  have m := (matrix_continuous f b).comp ((moving_continuous q).comp continuous_inv)
  have s := (spin_continuous b).comp continuous_inv
  have c : Continuous (character q) := by
    unfold character dotProduct Matrix.mulVec
    fun_prop
  exact (c.comp shift_continuous).smul ((s.matrix_transpose.matrix_mul m).matrix_mul s)

theorem amplitude_motion (f : Test) (b : Bool) (p : Point) :
    Continuous (fun g : Lifted => amplitude (testAction g f) b 1 p) := by
  simp only [amplitude,shell_matrix,Matrix.trace,diag_apply]
  have c : Continuous (fun g : Lifted =>
      testMatrix (testAction g f) b (cone p) * strength (sheet b p)) :=
    (changed_continuous f b _).matrix_mul continuous_const
  exact continuous_finsetSum _ fun i _ => c.matrix_elem i i

end
end Theory.MaxwellReadings.Radiation
