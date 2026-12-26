import Mathlib
import math.Irreducible

/-!
# Radial and azimuthal integrals for the regulated photon field

Each light-cone coordinate has an exponential cutoff. The powers arise
from the two spinor indices of the field strength.
-/
namespace Theory.PhotonMoments
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

def term (n : ℕ) (a : ℂ) (x : ℝ) := (x : ℂ)^n * Complex.exp (-a * x)

variable {a : ℂ}

theorem magnitude (n : ℕ) (a : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖term n a x‖ = x^(n : ℝ) * Real.exp (-a.re * x) := by
  simp [term, norm_pow, Complex.norm_exp, abs_of_nonneg hx]

theorem finite (ha : 0 < a.re) (n : ℕ) : IntegrableOn (term n a) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := (n:ℝ)) (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) one_pos ha
  have hc : Continuous (term n a) := by unfold term; fun_prop
  refine h.mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.rpow_one, magnitude n a (le_of_lt hx)]

theorem decay (ha : 0 < a.re) (n : ℕ) : Tendsto (term n a) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n a.re ha).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx using (magnitude n a hx).symm

theorem integral_term (ha : 0 < a.re) (n : ℕ) :
    (∫ x in Ioi (0:ℝ), term n a x) = (n.factorial : ℂ) / a^(n+1) := by
  have hn : a ≠ 0 := by rintro rfl; simp at ha
  induction n with
  | zero =>
    simpa [term] using integral_exp_mul_complex_Ioi (a := -a) (by simpa) 0
  | succ n ih =>
    have hd (x : ℝ) (_ : x ∈ Ici 0) :
        HasDerivAt (term (n+1) a) (((n:ℂ)+1) * term n a x - a * term (n+1) a x) x := by
      have dx : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
        simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
      refine ((dx.pow (n+1)).mul (dx.const_mul (-a)).cexp).congr_deriv ?_
      simp only [term, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    have i := (finite ha n).const_mul ((n:ℂ)+1)
    have j := (finite ha (n+1)).const_mul a
    have eq := integral_Ioi_of_hasDerivAt_of_tendsto' hd (i.sub j) (decay ha _)
    rw [integral_sub i j, integral_const_mul, integral_const_mul, ih] at eq
    rw [show term (n+1) a 0 = 0 by simp [term], sub_zero] at eq
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ _ (n+1)]
    field_simp at eq ⊢
    linear_combination -eq

def harmonic (n : ℤ) (t : ℝ) :=
  Complex.exp (n * (2 * (Real.pi : ℂ) * Complex.I) * t)

theorem reverse (n : ℤ) (t : ℝ) : conj (harmonic n t) = harmonic (-n) t := by
  rw [harmonic, harmonic, ← Complex.exp_conj]
  simp [map_ofNat]

theorem pair (m n : ℤ) (t : ℝ) :
    conj (harmonic m t) * harmonic n t = harmonic (n-m) t := by
  rw [reverse, harmonic, harmonic, harmonic, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem angular (n : ℤ) :
    (∫ t in Ioo (0:ℝ) 1, harmonic n t) = if n = 0 then 1 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases h : n = 0
  · simp [harmonic, h]
  have hn : (n:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast h)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  unfold harmonic
  rw [integral_exp_mul_complex hn, ite_eq_right h, Complex.ofReal_one, mul_one,
    Complex.exp_int_mul_two_pi_mul_I]
  simp

end
end Theory.PhotonMoments
