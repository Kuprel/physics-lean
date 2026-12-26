import math.D3Harmonics

/-!
# Uniform symplectic measure in the squared-size coordinate

The projective coordinate is w = √(x/(1-x)) exp(2πit).
The Hermitian density on its kth monomial is x^k (1-x)^(N-k).
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Set Real PhotonMoments
open scoped ComplexConjugate

def modulus (x : ℝ) := x / (1-x)
def coordinate (x t : ℝ) := (√(modulus x):ℂ) * harmonic 1 t

variable {x : ℝ}

theorem jacobian (N : ℝ) (h : x ∈ Ioo (0:ℝ) 1) :
    curvature N (modulus x) * deriv modulus x = N := by
  have a := (sub_pos.mpr h.2).ne'
  have d : HasDerivAt modulus (1/(1-x)^2) x := by
    apply ((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub 1) a).congr_deriv
    ring
  have e : 1+modulus x = (1-x)⁻¹ := by unfold modulus; field_simp; ring
  rw [d.deriv,curvature,e]
  field_simp

theorem coordinate_sq (h : x ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    ‖coordinate x t‖^2 = modulus x := by
  have e : ‖harmonic 1 t‖ = 1 := by simp [PhotonMoments.harmonic,Complex.norm_exp]
  rw [coordinate,norm_mul,e,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    sq_sqrt (show 0 ≤ modulus x from (interior h).1.le)]

theorem metric_size (N : ℕ) (h : x ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    metric N (coordinate x t) = (1-x)^N := by
  have a := sub_pos.mpr h.2
  have e : 1+modulus x = (1-x)⁻¹ := by unfold modulus; field_simp; ring
  rw [metric,kahler,coordinate_sq h,e,Real.log_inv,mul_neg,neg_neg,Real.exp_natCast_mul,
    Real.exp_log a]

theorem density_power {N k : ℕ} (hk : k ≤ N) (h : x ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    metric N (coordinate x t) * (√(modulus x)^k)^2 = x^k * (1-x)^(N-k) := by
  have a := sub_pos.mpr h.2
  rw [metric_size _ h,pow_right_comm,sq_sqrt (show 0 ≤ modulus x from (interior h).1.le),modulus,div_pow,
    pow_sub₀ _ a.ne' hk]
  field_simp

theorem coordinate_pair (N j l : ℕ) (x t : ℝ) :
    (metric N (coordinate x t):ℂ) * conj (coordinate x t ^ j) * coordinate x t ^ l =
      ((metric N (coordinate x t) * √(modulus x)^j * √(modulus x)^l : ℝ):ℂ) *
        harmonic ((l:ℤ)-j) t := by
  have e (k : ℕ) : coordinate x t ^ k = (√(modulus x):ℂ)^k * harmonic k t := by
    rw [coordinate,mul_pow,harmonic_power]
  rw [e j,e l,map_mul,map_pow,Complex.conj_ofReal,← pair]
  push_cast
  ring

end
end Theory.Giant
