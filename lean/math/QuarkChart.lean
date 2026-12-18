import math.QuarkPhase
import math.MassReflection

/-!
# Four independent coordinates on a three-family chart

The first row and first column are made real and strictly positive.
Choose their first three independent entries and a point on the unit
circle freely. A product of three explicit unitaries realizes them.
-/
namespace Theory.QuarkChart
noncomputable section
open Matrix YukawaSpectrum QuarkConvention QuarkPhase MassRephasing MassBlocks
variable {a b d : ℝ} {z : ℂ}

def rot (x y : ℝ) : CKM := !![1,0,0; 0,x,y; 0,-y,x]

def core (a s : ℝ) (z : ℂ) : CKM := !![a,s,0; s,-a,0; 0,0,-z]

private theorem rc {x y : ℝ} (h : x^2 + y^2 = 1) :
    (x:ℂ)^2 + (y:ℂ)^2 = 1 := by exact_mod_cast h

theorem rot_unit {x y : ℝ} (h : x^2 + y^2 = 1) :
    (rot x y)ᴴ * rot x y = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_three,conjTranspose_apply,rot,
      of_apply,cons_val_zero,cons_val_one,cons_val,Complex.star_def,Matrix.one_apply] <;>
    norm_num <;> first | ring1 | linear_combination rc h

theorem core_unit {s : ℝ} (h : a^2 + s^2 = 1) (hz : ‖z‖ = 1) :
    (core a s z)ᴴ * core a s z = 1 := by
  have e : (starRingEnd ℂ) z * z = 1 := by rw [mul_comm]; exact cancel hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_three,conjTranspose_apply,core,
      of_apply,cons_val_zero,cons_val_one,cons_val,Complex.star_def,Matrix.one_apply] <;>
    norm_num <;> first | ring1 | linear_combination rc h | exact e

theorem rot_det {x y : ℝ} (h : x^2 + y^2 = 1) : (rot x y).det = 1 := by
  simp [rot,det_fin_three]
  linear_combination rc h

theorem core_det {s : ℝ} (h : a^2 + s^2 = 1) (z : ℂ) : (core a s z).det = z := by
  simp [core,det_fin_three]
  linear_combination z * rc h

def gap (a b : ℝ) := Real.sqrt (1 - a^2 - b^2)
def width (a : ℝ) := Real.sqrt (1 - a^2)

structure Valid (a b d : ℝ) (z : ℂ) : Prop where
  corner : 0 < a
  top : 0 < b
  side : 0 < d
  row : a^2+b^2 < 1
  col : a^2+d^2 < 1
  phase : ‖z‖ = 1

theorem pos (h : a^2+b^2 < 1) : 0 < width a := Real.sqrt_pos.mpr (by nlinarith)
theorem positive (h : a^2+b^2 < 1) : 0 < gap a b := Real.sqrt_pos.mpr (by linarith)

theorem sphere (h : a^2+b^2 < 1) : a^2 + width a ^ 2 = 1 := by
  rw [width,Real.sq_sqrt (by nlinarith)]
  ring

theorem circle (h : a^2+b^2 < 1) :
    (b / width a)^2 + (gap a b / width a)^2 = 1 := by
  rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2 (pos h).ne'),one_mul,
    gap,Real.sq_sqrt (by linarith)]
  linarith [sphere h]

def matrix (a b d : ℝ) (z : ℂ) :=
  rot (d / width a) (-(gap a d / width a)) * core a (width a) z *
    rot (b / width a) (gap a b / width a)

theorem unitary (h : Valid a b d z) : (matrix a b d z)ᴴ * matrix a b d z = 1 :=
  product (product (rot_unit (by rw [neg_sq]; exact circle h.col))
    (core_unit (sphere h.row) h.phase)) (rot_unit (circle h.row))

theorem det (h : Valid a b d z) : (matrix a b d z).det = z := by
  rw [matrix,det_mul,det_mul,rot_det (circle h.row),core_det (sphere h.row),
    rot_det (by rw [neg_sq]; exact circle h.col),one_mul,mul_one]

theorem top (h : Valid a b d z) (j : Index) :
    matrix a b d z 0 j = ![(a:ℂ),b,gap a b] j := by
  have hn := Complex.ofReal_ne_zero.mpr (pos h.row).ne'
  fin_cases j <;> simp [matrix,rot,core,Matrix.mul_apply,Fin.sum_univ_three] <;>
    field_simp

theorem side (h : Valid a b d z) (i : Index) :
    matrix a b d z i 0 = ![(a:ℂ),d,gap a d] i := by
  have hn := Complex.ofReal_ne_zero.mpr (pos h.row).ne'
  fin_cases i <;> simp [matrix,rot,core,Matrix.mul_apply,Fin.sum_univ_three] <;>
    field_simp


theorem front (h : Valid a b d z) : Front (matrix a b d z) := by
  constructor
  · intro j
    rw [top h]
    fin_cases j <;> simp [abs_of_pos h.corner,abs_of_pos h.top,abs_of_pos (positive h.row)]
  · intro i
    rw [side h]
    fin_cases i <;> simp [abs_of_pos h.corner,abs_of_pos h.side,abs_of_pos (positive h.col)]

theorem no_zeros (h : Valid a b d z) (i : Index) :
    matrix a b d z 0 i ≠ 0 ∧ matrix a b d z i 0 ≠ 0 := by
  rw [top h,side h]
  fin_cases i <;> constructor <;> apply Complex.ofReal_ne_zero.mpr <;>
    first | exact h.corner.ne' | exact h.top.ne' | exact h.side.ne' |
      exact (positive h.row).ne' | exact (positive h.col).ne'

theorem edge (h : Valid a b d z) :
    ‖matrix a b d z 0 0‖ = a ∧ ‖matrix a b d z 0 1‖ = b ∧ ‖matrix a b d z 1 0‖ = d := by
  rw [top h,top h,side h]
  simp [abs_of_pos h.corner,abs_of_pos h.top,abs_of_pos h.side]

theorem chart (h : Valid a b d z) :
    matrix a b d z = parametrization a b (gap a b) d (gap a d) z := by
  have hf := front h
  have hw : weight (matrix a b d z) ≠ 0 := by
    rw [weight,top h,top h]
    change (b:ℂ)^2 + (gap a b:ℂ)^2 ≠ 0
    exact_mod_cast (add_pos_of_pos_of_nonneg (sq_pos_of_pos h.top) (sq_nonneg (gap a b))).ne'
  rw [reconstruct (unitary h) hf hw,det h,(edge h).1,(edge h).2.1,(edge h).2.2,
    top h 2,side h 2]
  simp [abs_of_pos (positive h.row),abs_of_pos (positive h.col)]

theorem covers {V : CKM} (hv : Vᴴ * V = 1) (hf : Front V)
    (hn : ∀ i, V 0 i ≠ 0 ∧ V i 0 ≠ 0) :
    Valid ‖V 0 0‖ ‖V 0 1‖ ‖V 1 0‖ V.det ∧
      V = matrix ‖V 0 0‖ ‖V 0 1‖ ‖V 1 0‖ V.det := by
  obtain ⟨ht,hs⟩ := spheres hv
  have h : Valid ‖V 0 0‖ ‖V 0 1‖ ‖V 1 0‖ V.det :=
    ⟨norm_pos_iff.mpr (hn 0).1,norm_pos_iff.mpr (hn 1).1,norm_pos_iff.mpr (hn 1).2,
      by linarith [sq_pos_of_pos (norm_pos_iff.mpr (hn 2).1)],
      by linarith [sq_pos_of_pos (norm_pos_iff.mpr (hn 2).2)],determinant hv⟩
  have hw : weight V ≠ 0 := by
    rw [weight,hf.top 1,hf.top 2]
    exact_mod_cast (add_pos_of_pos_of_nonneg (sq_pos_of_pos h.top) (sq_nonneg ‖V 0 2‖)).ne'
  refine ⟨h,?_⟩
  rw [chart h,gap,gap,show 1 - ‖V 0 0‖ ^ 2 - ‖V 0 1‖ ^ 2 = ‖V 0 2‖ ^ 2 by linarith,
    show 1 - ‖V 0 0‖ ^ 2 - ‖V 1 0‖ ^ 2 = ‖V 2 0‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact reconstruct hv hf hw

end
end Theory.QuarkChart
