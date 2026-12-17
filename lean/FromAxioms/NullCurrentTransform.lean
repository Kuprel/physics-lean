import FromAxioms.NullScalarMode

/-!
# Fourier inversion for the null current

We use angular frequency throughout. The derivative of the scalar
has positive-frequency amplitude p f(p). Fourier inversion vanishes
on the opposite half-line. These are the two ingredients in the
canonical symplectic identity.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

def wave (f : ℝ → ℂ) (u : ℝ) := ∫ p : ℝ, LightFront.unit (-p*u) * f p

theorem wave_fourier (f : ℝ → ℂ) (u : ℝ) : wave f u = 𝓕 f (factor*u) := by
  rw [Real.fourier_real_eq_integral_exp_smul,wave]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [show -2 * π * p * (factor*u) = -p*u by unfold factor;field_simp [Real.pi_ne_zero],
    smul_eq_mul,LightFront.unit]

theorem wave_integrable (g : 𝓢(ℝ,ℂ)) : Integrable (wave g) := by
  have h : Integrable (𝓕 (g : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 g).integrable
  simp only [show wave g = fun u => 𝓕 (g : ℝ → ℂ) (factor*u) from funext (wave_fourier _)]
  exact h.comp_mul_left' factor_pos.ne'

theorem wave_invert (g : 𝓢(ℝ,ℂ)) (q : ℝ) :
    (∫ u : ℝ, LightFront.unit (u*q) * wave g u) = (2*π:ℂ) * g q := by
  have i : Integrable (𝓕 (g : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 g).integrable
  let G := fun u : ℝ => LightFront.unit (2*π*u*q) * 𝓕 (g : ℝ → ℂ) u
  have e : (∫ u, G u) = g q := by
    have k := congrFun (g.continuous.fourierInv_fourier_eq g.integrable i) q
    rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at k
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun u => ?_)) k
    simp only [G,LightFront.unit,show -2*π*u*(-q) = 2*π*u*q by ring,smul_eq_mul]
  have j : (fun u => LightFront.unit (u*q) * wave g u) = fun u => G (factor*u) := by
    funext u
    rw [wave_fourier]
    unfold G
    rw [show 2*π*(factor*u)*q = u*q by unfold factor;field_simp [Real.pi_ne_zero]]
  rw [j,Measure.integral_comp_mul_left G factor,e,abs_of_pos (inv_pos.mpr factor_pos),
    factor,inv_inv,real_smul,ofReal_mul,ofReal_ofNat]

namespace Mode

variable (v : Mode)

def current (ℏ u : ℝ) := (κ ℏ:ℂ)/2 * wave v.value u

theorem current_integrable (ℏ : ℝ) : Integrable (v.current ℏ) :=
  (wave_integrable (v.value_compact.toSchwartzMap v.value_smooth)).const_mul _

theorem potential_deriv (ℏ u : ℝ) :
    HasDerivAt (v.potential ℏ) (v.current ℏ u) u := by
  have i : Integrable v.f := v.smooth.continuous.integrable_of_hasCompactSupport v.compact
  have j : Integrable (fun x : ℝ => x • v.f x) :=
    (continuous_id.smul v.smooth.continuous).integrable_of_hasCompactSupport v.compact.smul_left
  have k := (Real.hasDerivAt_fourier i j (factor*u)).scomp u
    (show HasDerivAt (fun t => factor*t) factor u by simpa using (hasDerivAt_id' u).const_mul factor)
  have eq : v.potential ℏ = fun t => I * κ ℏ / 2 * (𝓕 v.f ∘ (fun r => factor*r)) t := by
    funext t
    rw [potential_eq,Function.comp_apply,← wave_fourier]
    rfl
  rw [eq]
  convert! k.const_mul (I * κ ℏ / 2) using 1
  rw [current,wave_fourier,Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul,real_smul,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [value,smul_eq_mul,factor,ofReal_inv,ofReal_mul,ofReal_ofNat]
  field_simp [Real.pi_ne_zero]
  ring_nf
  simp [I_sq]

theorem current_inverse (ℏ q : ℝ) :
    (∫ u : ℝ, LightFront.unit (u*q) * v.current ℏ u) = π * (κ ℏ:ℂ) * v.value q := by
  have h : (∫ u : ℝ, LightFront.unit (u*q) * wave v.value u) = (2*π:ℂ) * v.value q :=
    wave_invert (v.value_compact.toSchwartzMap v.value_smooth) q
  simp only [current,mul_left_comm (LightFront.unit _) ((κ ℏ:ℂ)/2)]
  rw [integral_const_mul,h]
  ring

theorem current_negative (ℏ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    (∫ u : ℝ, LightFront.unit (-q*u) * v.current ℏ u) = 0 := by
  simp_rw [mul_comm (-q)]
  rw [current_inverse,v.absent (neg_nonpos.mpr hq),mul_zero]

theorem creation_inverse (ℏ q : ℝ) :
    (∫ u : ℝ, LightFront.unit (-q*u) * conj (v.current ℏ u)) = π * (κ ℏ:ℂ) * conj (v.value q) := by
  have e := congrArg (starRingEnd ℂ) (v.current_inverse ℏ q)
  rw [← integral_conj,map_mul,map_mul,conj_ofReal,conj_ofReal] at e
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun u => ?_)) e
  dsimp only
  rw [map_mul,LightFront.unit,LightFront.unit,← exp_conj,map_mul,conj_ofReal,conj_I]
  simp [mul_comm]

end Mode

end
end FromAxioms.NullStress
