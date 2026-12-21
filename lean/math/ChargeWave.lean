import math.BoostCone
import math.ChargeAverage

/-!
# The one-particle Fourier kernel at complex rapidity

In the closed strip the imaginary displacement pairs nonnegatively
with the full forward cone. The two horizontal edges are conjugate
and the midpoint gives a real Laplace factor.
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

open BoostAxis
open scoped ComplexConjugate
variable {r t : ℝ} {z : ℂ} {p : V} {ν : Measure V} [IsFiniteMeasure ν]

def multiplier (t : ℝ) (p : V) := 1 - cos (t*p 3)

theorem multiplier_range (t : ℝ) (p : V) : multiplier t p ∈ Icc (0:ℝ) 2 := by
  unfold multiplier
  exact ⟨sub_nonneg.mpr (cos_le_one _),by linarith only [neg_one_le_cos (t*p 3)]⟩

def argument (r : ℝ) (z : ℂ) (p : V) :=
  (r:ℂ) * (Complex.cosh z * (p 0:ℂ) + Complex.sinh z * (p 3:ℂ)) * Complex.I

def wave (r t : ℝ) (z : ℂ) (p : V) :=
  Complex.exp (argument r z p) * (multiplier t p : ℂ)

def waveD (r t : ℝ) (z : ℂ) (p : V) :=
  Complex.exp (argument r z p) *
    ((r:ℂ) * (Complex.sinh z * (p 0:ℂ) + Complex.cosh z * (p 3:ℂ)) * Complex.I) *
      (multiplier t p : ℂ)

theorem wave_derivative (r t : ℝ) (z : ℂ) (p : V) :
    HasDerivAt (fun w => wave r t w p) (waveD r t z p) z := by
  have h := ((((Complex.hasDerivAt_cosh z).mul_const (p 0:ℂ)).add
    ((Complex.hasDerivAt_sinh z).mul_const (p 3:ℂ))).const_mul (r:ℂ)).mul_const Complex.I
  exact h.cexp.mul_const _

theorem argument_re (r : ℝ) (z : ℂ) (p : V) :
    (argument r z p).re = -(r*sin z.im*B z.re p 3) := by
  have e := Complex.re_add_im z
  rw [argument,← e,Complex.cosh_add,Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
  rw [e,last]
  simp only [← Complex.ofReal_sinh,← Complex.ofReal_cosh,← Complex.ofReal_sin,
    ← Complex.ofReal_cos,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem wave_bound (l : 0 ≤ r) (t : ℝ) (h : z.im ∈ Icc 0 π) (u : future p) :
    ‖wave r t z p‖ ≤ 2 := by
  rw [wave,norm_mul,Complex.norm_exp,argument_re,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (multiplier_range t p).1]
  refine (mul_le_of_le_one_left (multiplier_range t p).1 ?_).trans (multiplier_range t p).2
  rw [exp_le_one_iff,neg_nonpos]
  exact mul_nonneg (mul_nonneg l (sin_nonneg_of_nonneg_of_le_pi h.1 h.2)) (forward _ u).2

theorem wave_low (r t s : ℝ) (p : V) :
    wave r t s p = mode r (B s p 0) * (multiplier t p : ℂ) := by
  simp only [wave,argument,mode,BoostAxis.first,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_cosh,Complex.ofReal_sinh]

theorem wave_high (r t s : ℝ) (p : V) :
    wave r t (s + π*Complex.I) p = conj (wave r t s p) := by
  rw [wave_low,wave,argument,Complex.cosh_add_pi_mul_I,Complex.sinh_add_pi_mul_I,
    mode,map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,BoostAxis.first,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_cosh,Complex.ofReal_sinh]
  ring_nf

theorem wave_mid (r t : ℝ) (p : V) :
    wave r t (((π/2:ℝ):ℂ)*Complex.I) p = ((exp (-r*p 3) * multiplier t p : ℝ):ℂ) := by
  rw [wave,argument,Complex.cosh_mul_I,Complex.sinh_mul_I,
    ← Complex.ofReal_cos,← Complex.ofReal_sin,cos_pi_div_two,sin_pi_div_two,
    Complex.ofReal_zero,Complex.ofReal_one,zero_mul,zero_add,one_mul,Complex.ofReal_mul,
    Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  congr 2
  linear_combination (r:ℂ) * (p 3:ℂ) * Complex.I_sq

end
end Theory.ChargeDecay
