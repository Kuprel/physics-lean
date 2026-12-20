import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bargmann monomials in the complex plane

Rotation invariance removes all off-diagonal moments. The diagonal
integral is the factorial appearing in the oscillator scalar product.
We use ordinary Lebesgue measure and keep the factor of π explicit.
-/
namespace Theory.PlaneGaussian
noncomputable section
set_option autoImplicit false
open MeasureTheory Complex
open Real (pi)
open scoped ComplexConjugate

def gaussian (z : ℂ) := Real.exp (-‖z‖^2)

def mixed (m n : ℕ) (z : ℂ) : ℂ := conj z ^ m * z ^ n * gaussian z

theorem radial (k : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ k * gaussian z) = pi * Real.Gamma (((k:ℝ)+2)/2) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := k) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  rw [show 2 * pi / 2 = pi by ring] at h
  exact h

theorem radial_integrable (k : ℕ) : Integrable fun z : ℂ => ‖z‖ ^ k * gaussian z := by
  by_contra h
  have a := radial k
  rw [integral_undef h] at a
  exact (mul_pos Real.pi_pos (Real.Gamma_pos_of_pos (by positivity))).ne a

theorem mixed_integrable (m n : ℕ) : Integrable (mixed m n) := by
  refine (radial_integrable (m+n)).mono' (by unfold mixed gaussian; fun_prop) ?_
  filter_upwards with z
  simp only [mixed, norm_mul, norm_pow, norm_conj, norm_real, Real.norm_eq_abs, gaussian,
    abs_of_pos (Real.exp_pos _), pow_add]
  exact le_rfl

theorem diagonal (m : ℕ) :
    (∫ z, mixed m m z) = (pi:ℂ) * m.factorial := by
  have e (z : ℂ) : mixed m m z = (↑(‖z‖ ^ (2*m) * gaussian z) : ℂ) := by
    rw [mixed, ← mul_pow, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, pow_mul,
      ofReal_mul]
    simp only [ofReal_pow]
  simp_rw [e]
  rw [integral_complex_ofReal, radial, Nat.cast_mul, Nat.cast_ofNat,
    show (2 * (m:ℝ)+2)/2 = (m:ℝ)+1 by ring, Real.Gamma_nat_eq_factorial, ofReal_mul,
    ofReal_natCast]

def phase (t : ℝ) := exp (t * I)

theorem invariant (m n : ℕ) (t : ℝ) :
    conj (phase t)^m * phase t^n * (∫ z, mixed m n z) = ∫ z, mixed m n z := by
  let R := rotation (Circle.exp t)
  rw [← integral_const_mul]
  refine Eq.trans ?_ (R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (mixed m n))
  apply integral_congr_ae
  filter_upwards with z
  rw [mixed, mixed, gaussian, gaussian, R.norm_map]
  change _ = conj (phase t * z)^m * (phase t * z)^n * _
  rw [map_mul, mul_pow, mul_pow]
  ring

theorem off_diagonal {m n : ℕ} (h : m ≠ n) : (∫ z, mixed m n z) = 0 := by
  let a := ∫ z, mixed m n z
  have g : HasDerivAt phase I 0 := by
    simpa [phase] using! (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const I).cexp)
  have d := (((g.star.pow m).mul (g.pow n)).mul_const a).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun t => (invariant m n t).symm))
  have e := d.unique (hasDerivAt_const (0:ℝ) a)
  simp [phase] at e
  have hn : ((n:ℂ) - m) * I ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)) I_ne_zero
  exact e.resolve_left fun eq => hn (by linear_combination eq)

theorem integral (m n : ℕ) :
    (∫ z, mixed m n z) = if m = n then (pi:ℂ) * m.factorial else 0 := by
  split
  · subst n; exact diagonal m
  · next h => exact off_diagonal h

end
end Theory.PlaneGaussian
