import Mathlib
import FromAxioms.Raychaudhuri
import FromAxioms.Curvature
import FromAxioms.Scales

namespace FromAxioms.Holography

open Set MeasureTheory Filter Topology Real Matrix
open FromAxioms.Curvature

section AdS

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- unit -/
def adsUnit (w : A) : Matrix (Fin 3) (Fin 3) A := !![1, 0, 0; 0, -w, 0; 0, 0, w]

/-- metric -/
def adsMetric (L : ℝ) (w : A) : Matrix (Fin 3) (Fin 3) A := (L ^ 2) • adsUnit w

/-- inverse -/
noncomputable def adsInverse (L : ℝ) (winv : A) : Matrix (Fin 3) (Fin 3) A :=
  (1 / L ^ 2) • adsUnit winv

/-- connection -/
def adsConnection (w : A) : Fin 3 → Matrix (Fin 3) (Fin 3) A :=
  ![!![0, 0, 0; 0, 1, 0; 0, 0, 1], !![0, w, 0; 1, 0, 0; 0, 0, 0], !![0, 0, -w; 0, 0, 0; 1, 0, 0]]

omit [Algebra ℝ A] in
theorem adsUnit_symm (w : A) : (adsUnit w)ᵀ = adsUnit w := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [adsUnit]

theorem adsMetric_symm (L : ℝ) (w : A) : (adsMetric L w)ᵀ = adsMetric L w := by
  rw [adsMetric, Matrix.transpose_smul, adsUnit_symm]

omit [Algebra ℝ A] in
theorem adsUnit_inverse (w winv : A) (hinv : w * winv = 1) : adsUnit w * adsUnit winv = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [adsUnit, Matrix.mul_apply, Fin.sum_univ_three, hinv]

theorem adsMetric_inverse (L : ℝ) (hL : L ≠ 0) (w winv : A) (hinv : w * winv = 1) :
    adsMetric L w * adsInverse L winv = 1 := by
  rw [adsMetric, adsInverse, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    adsUnit_inverse w winv hinv]
  have h : L ^ 2 * (1 / L ^ 2) = (1 : ℝ) := by field_simp
  rw [h, one_smul]

omit [Algebra ℝ A] in
theorem adsConnection_torsion_free (w : A) : TorsionFree (adsConnection w) := by
  intro c a b
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [adsConnection]

variable (δ : Fin 3 → Derivation ℝ A A)

theorem adsUnit_compatible (w : A) (hw0 : δ 0 w = 2 * w) (hw1 : δ 1 w = 0) (hw2 : δ 2 w = 0) :
    Compatible δ (adsConnection w) (adsUnit w) := by
  intro c
  refine Matrix.ext fun a b => ?_
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [adsConnection, adsUnit, Matrix.mul_apply, Fin.sum_univ_three, hw0, hw1, hw2] <;> ring

theorem adsMetric_compatible (L : ℝ) (w : A) (hw0 : δ 0 w = 2 * w) (hw1 : δ 1 w = 0)
    (hw2 : δ 2 w = 0) : Compatible δ (adsConnection w) (adsMetric L w) := by
  intro c
  rw [adsMetric, dMat_smul_real, adsUnit_compatible δ w hw0 hw1 hw2 c, Matrix.mul_smul,
    Matrix.smul_mul, smul_add]

theorem ads_ricci_entries (w : A) (hw0 : δ 0 w = 2 * w) :
    ricci δ (adsConnection w) = !![-2, 0, 0; 0, 2 * w, 0; 0, 0, -(2 * w)] := by
  refine Matrix.ext fun b d => ?_
  fin_cases b <;> fin_cases d <;>
    simp [ricci, curvature, adsConnection, Matrix.mul_apply, Fin.sum_univ_three, hw0]
  ring

end AdS

end FromAxioms.Holography
