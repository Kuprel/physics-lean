import FromAxioms.ComptonTrace

/-!
# Laboratory squared matrix element

Strip the electric coupling from `compton`. There is one factor of m
from the incoming spinor normalization, 1/(2(E+m)) from the adjoint
rows and 1/4 from averaging over incident spin and polarization.
-/
namespace FromAxioms.Compton
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate

def sumSpin (m w v s c E X Z : ℝ) (j a b : Fin 2) :=
  ∑ k, ‖compton m (initial m) (w • ray 0 1) (v • ray s c) (pol 0 1 a) (pol s c b)
    (rest j) (star (basis m E X Z k))‖^2

def average (e m w v s c : ℝ) :=
  e^4 * m / (4 * (2*(m+w-v+m))) *
    ∑ j, ∑ a, ∑ b, sumSpin m w v s c (m+w-v) (-v*s) (w-v*c) j a b

variable {m w v s c : ℝ}

theorem recoil_shell (hc : s^2+c^2 = 1) (h : m*(w-v) = w*v*(1-c)) :
    shell m (m+w-v) (-v*s) (w-v*c) := by
  unfold shell
  linear_combination 2*h - v^2*hc

theorem spin_value (hm : 0 < m) (hw : 0 < w) (hv : 0 < v) (hc : s^2+c^2 = 1)
    {E X Z : ℝ} (h : shell m E X Z) (j a b : Fin 2) :
    sumSpin m w v s c E X Z j a b = ((2*m)⁻¹)^2 * (2*(E+m)) *
      (quadratic (recoil m E X Z) (reduced s c j a b)).re := by
  simp only [sumSpin,both hm hw.ne' hv.ne' hc,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,neg_sq,← Finset.mul_sum,summed h]
  ring

theorem tree_square (hm : 0 < m) (hw : 0 < w) (hv : 0 < v) (hle : v ≤ w)
    (hc : s^2+c^2 = 1) (h : m*(w-v) = w*v*(1-c)) (e : ℝ) :
    average e m w v s c = 2*e^4 * (v/w + w/v - s^2) := by
  have hp : 0 < m+w-v+m := by linarith
  have ht := congrArg Complex.re (trace_value hc m (m+w-v) (-v*s) (w-v*c))
  simp only [total,Complex.re_sum,Complex.ofReal_re] at ht
  simp only [average,spin_value hm hw hv hc (recoil_shell hc h),← Finset.mul_sum,ht]
  have he : v/w+w/v = 2+(w-v)*(1-c)/m := by
    field_simp
    linear_combination (w-v)*h
  rw [he]
  field_simp
  ring_nf
  rw [eq_sub_of_add_eq hc]
  ring


end
end FromAxioms.Compton
