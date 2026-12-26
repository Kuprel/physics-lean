import Mathlib
import math.Irreducible

/-!
# Redshift, adiabatic sound speed and comoving acoustic distance

Use FLRW cosmic time, with ω = dt/dλ in a fixed normalization of the
photon affine parameter. The spatial speed squared is measured with the
time-independent comoving metric. A freely streaming mode preserves its
occupation. In the tight-coupling regime the radiation and pressureless
baryons undergo the same local adiabatic compression.
-/
namespace Theory.PhotonFluid
open Real Set
noncomputable section

/-- Nullity and the time component of the geodesic equation imply the
frequency law between arbitrary endpoints of the ray segment. -/
theorem redshift {a t ω v2 : ℝ → ℝ} {u v c : ℝ} (hc : 0 < c)
    (ha : ∀ s ∈ uIcc u v, 0 < a (t s))
    (dt : ∀ s ∈ uIcc u v, HasDerivAt t (ω s) s)
    (da : ∀ s ∈ uIcc u v, DifferentiableAt ℝ a (t s))
    (null : ∀ s ∈ uIcc u v, a (t s)^2 * v2 s = c^2 * ω s^2)
    (geodesic : ∀ s ∈ uIcc u v,
      HasDerivAt ω (-a (t s) * deriv a (t s) * v2 s / c^2) s) :
    ω v = ω u * (a (t u) / a (t v)) := by
  have conserved (s) (hs : s ∈ uIcc u v) :
      HasDerivAt (fun r => a (t r) * ω r) 0 s := by
    refine ((((da s hs).hasDerivAt.comp s (dt s hs))).mul (geodesic s hs)).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    linear_combination -deriv a (t s) * (null s hs)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ))
    conserved (continuous_const.intervalIntegrable _ _)
  rw [intervalIntegral.integral_zero] at e
  have hz := ha v right_mem_uIcc
  rw [← mul_div_assoc,eq_div_iff hz.ne']
  linarith

/-- The argument of the Planck law uses frequency and temperature in the
same units. It identifies the redshifted temperature from a single mode. -/
def occupation (ω T : ℝ) := 1 / (exp (ω/T)-1)

theorem blackbody {ω T a b T' : ℝ} (hw : 0 < ω) (ht : 0 < T)
    (ht' : 0 < T') :
    occupation (ω * (a/b)) T' = occupation ω T ↔ T' = T * (a/b) := by
  simp only [occupation,one_div,inv_inj,sub_left_inj,exp_eq_exp]
  rw [div_eq_div_iff ht'.ne' ht.ne',mul_assoc, mul_right_inj' hw.ne', mul_comm (a/b), eq_comm]

/-- Compression z multiplies baryon number per volume by z³ and the
energy per photon by z. The pressure comes from radiation alone. -/
def energy (B R z : ℝ) := B*z^3 + R*z^4
def pressure (R z : ℝ) := R*z^4/3

def soundSq (c B R : ℝ) :=
  c^2 * deriv (pressure R) 1 / deriv (energy B R) 1

theorem sound {c B R : ℝ} (hb : 0 ≤ B) (hr : 0 < R) :
    soundSq c B R = c^2 / (3 * (1 + 3*B/(4*R))) := by
  have d := hasDerivAt_id' (1:ℝ)
  have ds : HasDerivAt (energy B R) (3*B+4*R) 1 := by
    refine (((d.pow 3).const_mul B).add ((d.pow 4).const_mul R)).congr_deriv ?_
    norm_num
    ring
  have dp : HasDerivAt (pressure R) (4*R/3) 1 := by
    refine (((d.pow 4).const_mul R).div_const 3).congr_deriv ?_
    norm_num
    ring
  rw [soundSq,ds.deriv,dp.deriv]
  have h : 0 < 3*B+4*R := by positivity
  field_simp
  ring

/-- Physical speed a(t) r'(t) determines the comoving sound horizon. -/
theorem horizon {r a cs : ℝ → ℝ} {t : ℝ} (start : r 0 = 0)
    (ha : ∀ u ∈ uIcc 0 t, 0 < a u)
    (vel : ∀ u ∈ uIcc 0 t, DifferentiableAt ℝ r u ∧ a u * deriv r u = cs u)
    (cont : ContinuousOn (fun u => cs u / a u) (uIcc 0 t)) :
    r t = ∫ u in (0:ℝ)..t, cs u / a u := by
  have dr (u) (hu : u ∈ uIcc 0 t) : HasDerivAt r (cs u / a u) u := by
    refine (vel u hu).1.hasDerivAt.congr_deriv ?_
    rw [eq_div_iff (ha u hu).ne',mul_comm,(vel u hu).2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dr cont.intervalIntegrable,start,sub_zero]

end
end Theory.PhotonFluid
