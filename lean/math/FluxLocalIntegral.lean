import math.FluxLocal
import math.FluxRadial

/-!
# The fixed-height point-hole integral

The q-th moment changes the two wavefunctions into the final
orbital's density. The radial response is averaged on this orbital
with its physical cutoff. We keep the sign of the amplitude.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open Multipole MeasureTheory Husimi Complex PlaneGaussian
open scoped ComplexConjugate

def orbitStep (N k q : ℕ) :=
  (mass N (N-k+q) / mass N (N-k)) / (N:ℝ)^q / q

def localFactor (N q : ℕ) : ℝ :=
  -(-1:ℝ)^q / ((Real.sqrt N)^q * Real.sqrt q)

variable {N k q : ℕ}

theorem radial_damping (hn : 0 < N) (q : ℕ) (Y : ℝ) (z : ℂ) :
    damping q Y (position N z) = shade (q+2) (Real.sqrt N * Y) z := by
  rw [damping,shade,position_norm hn,units_eq hn,div_pow ‖z‖,mul_pow,
    Real.sq_sqrt (by positivity)]
  congr 1
  field_simp

theorem point_eq (hn : 0 < N) (q : ℕ) (Y : ℝ) (z : ℂ) :
    point N q Y z = localFactor N q * (shade (q+2) (Real.sqrt N * Y) z:ℂ) * z^q := by
  rw [point,window,radial_damping hn,position,units_eq hn,Complex.real_smul,mul_pow,
    localFactor]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem point_weight (hn : 0 < N) (m q : ℕ) (Y : ℝ) (z : ℂ) :
    point N q Y z * mixed (m+q) m z =
      localFactor N q * ((shade (q+2) (Real.sqrt N * Y) z * weightAt (m+q) z:ℝ):ℂ) := by
  have h : mixed (m+q) (m+q) z = (weightAt (m+q) z:ℂ) := by
    rw [mixed,← mul_pow,← normSq_eq_conj_mul_self,normSq_eq_norm_sq,weightAt,
      pow_mul,ofReal_mul]
    simp only [ofReal_pow]
  rw [point_eq hn,ofReal_mul,← h,mixed,mixed,pow_add,pow_add]
  ring

theorem focus_raw (hn : 0 < N) (hk : k ≤ N) (hd : q ≤ k) (Y : ℝ) :
    focus N k q Y = ((localFactor N q * partialMass N (N-k+q) (q+2) (Real.sqrt N * Y) /
      Real.sqrt (mass N (N-k+q) * mass N (N-k)):ℝ):ℂ) := by
  rw [focus,transition_pair hn,show N-(k-q) = N-k+q by omega,ofReal_div,ofReal_mul,
    partialMass,← integral_complex_ofReal,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  rw [pair,← mul_div_assoc,point_weight hn]

theorem step_sqrt (hn : 0 < N) (k q : ℕ) :
    Real.sqrt (orbitStep N k q) =
    mass N (N-k+q) / (Real.sqrt (mass N (N-k+q) * mass N (N-k)) *
      ((Real.sqrt N)^q * Real.sqrt q)) := by
  have a := mass_pos hn (N-k+q)
  have b := mass_pos hn (N-k)
  have c := Real.sqrt_pos.mpr a
  rw [orbitStep,Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),Real.sqrt_div a.le,
    Real.sqrt_mul a.le,show Real.sqrt ((N:ℝ)^q) = (Real.sqrt N)^q by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),← pow_mul,Nat.mul_comm q,pow_mul,
        Real.sq_sqrt (by positivity)],div_div,div_div]
  rw [mul_assoc (Real.sqrt (mass N (N-k+q))),← div_div (mass N (N-k+q)),
    show mass N (N-k+q) / Real.sqrt (mass N (N-k+q)) = Real.sqrt (mass N (N-k+q)) by
      rw [div_eq_iff c.ne',← sq,Real.sq_sqrt a.le]]

theorem focus_eq (hn : 0 < N) (hk : k ≤ N) (hd : q ≤ k) (Y : ℝ) :
    focus N k q Y = (radial N (N-k+q) (q+2) (Real.sqrt N * Y):ℂ) *
      (-(-1:ℂ)^q * (Real.sqrt (orbitStep N k q):ℂ)) := by
  rw [focus_raw hn hk hd,step_sqrt hn,localFactor,radial]
  push_cast
  have h := ofReal_ne_zero.mpr (mass_pos hn (N-k+q)).ne'
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

end
end Theory.Droplet.Flux.Position
