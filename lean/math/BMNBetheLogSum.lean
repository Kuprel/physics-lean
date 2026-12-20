import math.BMNBetheUnit

/-!
# Summing the two adjacent harmonics by the Taylor series of the logarithm
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real

def kernel (z : ℂ) := z+(1-z)*Complex.log (1-z)
def weight (m : ℕ) : ℝ := 1/(((m:ℝ)+1)*(m+2))

theorem kernel_sum {z : ℂ} (h : ‖z‖ < 1) :
    HasSum (fun m : ℕ => z^(m+2) * (weight m:ℂ)) (kernel z) := by
  have t := Complex.hasSum_taylorSeries_neg_log' h
  have k : HasSum (fun m : ℕ => z^(m+2)/((m:ℂ)+2)) (-Complex.log (1-z)-z) := by
    have u : HasSum (fun m : ℕ => z^((m+1)+1)/(((m+1:ℕ):ℂ)+1))
        (-Complex.log (1-z)-z) := by
      rw [hasSum_nat_add_iff (f := fun m : ℕ => z^(m+1)/((m:ℂ)+1)) 1]
      simpa using t
    simpa [add_assoc,one_add_one_eq_two] using u
  have f := (t.mul_left z).sub k
  rw [show z * -Complex.log (1-z) - (-Complex.log (1-z)-z) = kernel z by
    unfold kernel; ring] at f
  refine f.congr_fun fun m => ?_
  unfold weight
  push_cast
  have a : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
  have b : (m:ℂ)+2 ≠ 0 := by exact_mod_cast (show m+2 ≠ 0 by omega)
  field_simp
  ring

theorem rotate (z x : ℝ) (m : ℕ) :
    (cis (-x) * (((z:ℂ) * cis (2*x))^(m+2) * (weight m:ℂ))).re =
      z^(m+2) * weight m * cos ((m+1:ℝ)*x+(m+2:ℝ)*x) := by
  have a : cis (-x) * (((z:ℂ) * cis (2*x))^(m+2) * (weight m:ℂ)) =
      (↑(z^(m+2)*weight m) : ℂ) * (cis (-x) * cis (2*x)^(m+2)) := by
    rw [mul_pow,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  rw [a,cis_pow,← cis_add,show -x+((m+2:ℕ):ℝ)*(2*x) =
      (m+1:ℝ)*x+(m+2:ℝ)*x by push_cast; ring,cis_formula]
  simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero]

def contrast (z x : ℝ) :=
  cos x*(kernel z).re - (cis (-x)*kernel (z*cis (2*x))).re

theorem contrast_sum {z : ℝ} (h : |z| < 1) (x : ℝ) :
    HasSum (fun m : ℕ => z^(m+2) * weight m *
      (2*sin ((m+1:ℝ)*x)*sin ((m+2:ℝ)*x))) (contrast z x) := by
  have t := kernel_sum (z := (z:ℂ)) (by simpa using h)
  have u := kernel_sum (z := z*cis (2*x)) (by simpa [norm_mul] using h)
  refine (((Complex.hasSum_re t).mul_left (cos x)).sub
    (Complex.hasSum_re (u.mul_left (cis (-x))))).congr_fun fun m => ?_
  rw [rotate,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,
    two_mul_sin_mul_sin,show (m+1:ℝ)*x-(m+2:ℝ)*x = -x by ring,cos_neg]
  ring


theorem contrast_eq (x : ℝ) {w : ℝ} (hw : 0 < w) :
    contrast (-ratio w) x = 2*x^2*ratio w^2*series x w := by
  have h := contrast_sum (z := -ratio w) (by rw [abs_neg]; exact ratio_bound hw) x
  refine h.unique (((series_sum x hw).mul_left _).congr_fun fun m => ?_)
  rw [← sinc_identity,← sinc_identity ((m+2:ℝ)*x),weight,term,pow_add]
  field_simp

theorem dressing_contrast {x w : ℝ} (hs : 0 < sin x) (hw : 0 < w) :
    sin x * dressing x w = -(w+1)*contrast (-ratio w) x := by
  have p : sinc x ≠ 0 := by
    rw [← sinc_identity] at hs
    exact right_ne_zero_of_mul hs.ne'
  rw [contrast_eq x hw,dressing,extra,← sinc_identity,ratio]
  field_simp

end
end Theory.PlaneWave.Bethe
