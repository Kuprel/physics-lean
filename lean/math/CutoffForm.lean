import Mathlib
import math.Irreducible

/-!
# Symmetric forms on a two-dimensional timelike boundary

Store the tt, tx and xx components in that order. The determinant
polarization includes both off-diagonal entries. Contractions below use
the inverse induced metric, including for non-diagonal cutoffs.
-/

namespace Theory.CutoffForm
noncomputable section
open Matrix

abbrev Form := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def mat (h : Form) : Mat := !![h 0,h 1;h 1,h 2]
def det (h : Form) := h 0 * h 2 - h 1 * h 1
def co (h k : Form) := h 0*k 2 + h 2*k 0 - 2*h 1*k 1
def vol (h : Form) := Real.sqrt (-det h)
def tr (h k : Form) := co h k / det h
def pairing (h k H : Form) := tr h k * tr h H - co k H / det h
def inv (h : Form) : Mat := (det h)⁻¹ • !![h 2,-h 1;-h 1,h 0]

theorem matrix_det (h : Form) : (mat h).det = det h := by
  simp [mat,Matrix.det_fin_two,det]

theorem inverse {h : Form} (he : det h ≠ 0) : mat h * inv h = 1 := by
  have a : mat h * !![h 2,-h 1;-h 1,h 0] = det h • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat,Matrix.mul_apply,Fin.sum_univ_two,det] <;> ring
  rw [inv,Matrix.mul_smul,a,inv_smul_smul₀ he]

theorem trace (h k : Form) : (inv h * mat k).trace = tr h k := by
  simp [inv,mat,Matrix.trace_fin_two,tr,co]
  ring

theorem contraction (h k H : Form) :
    (inv h * mat k * inv h * mat H).trace = pairing h k H := by
  by_cases hd : det h = 0
  · simp [inv,pairing,tr,hd]
  simp [inv,mat,Matrix.trace_fin_two,pairing,tr,co]
  field_simp
  unfold det
  ring

theorem positive {h : Form} (he : det h < 0) : 0 < vol h :=
  Real.sqrt_pos.mpr (neg_pos.mpr he)

theorem square {h : Form} (he : det h < 0) : vol h ^ 2 = -det h :=
  Real.sq_sqrt (neg_nonneg.mpr he.le)

theorem co_self (h : Form) : co h h = 2 * det h := by unfold co det;ring

theorem kinetic {h : Form} (he : det h < 0) (K : Form) :
    vol h * ((inv h * mat K).trace^2 - ((inv h * mat K)*(inv h * mat K)).trace) =
      -2 * det K / vol h := by
  rw [← Matrix.mul_assoc,contraction,trace,pairing,co_self, sq,← sub_add,
    sub_self,zero_add]
  have hv := positive he
  rw [← neg_neg (det h),← square he]
  field_simp

variable {f : ℝ → Form} {H : Form} {t : ℝ}

theorem det_rate (hd : HasDerivAt f H t) :
    HasDerivAt (fun r => det (f r)) (co (f t) H) t := by
  have d := hasDerivAt_pi.mp hd
  exact (((d 0).fun_mul (d 2)).sub ((d 1).fun_mul (d 1))).congr_deriv (by unfold co;ring)

theorem volume_rate (hd : HasDerivAt f H t) (he : det (f t) < 0) :
    HasDerivAt (fun r => vol (f r)) (-co (f t) H / (2 * vol (f t))) t :=
  (det_rate hd).neg.sqrt (neg_ne_zero.mpr he.ne)

theorem volume_normal (hd : HasDerivAt f (H+H) t) (he : det (f t) < 0) :
    HasDerivAt (fun r => vol (f r)) (vol (f t) * tr (f t) H) t := by
  refine (volume_rate hd he).congr_deriv ?_
  have hv := positive he
  rw [tr,← neg_neg (det (f t)),← square he]
  simp only [co,Pi.add_apply]
  field_simp
  ring

end
end Theory.CutoffForm
