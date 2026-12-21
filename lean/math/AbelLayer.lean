import math.AbelFubini
import math.AbelPlane
import math.MassKernel

/-!
# The square root in the mass shell as a length

At energy E above the mass m the allowed momenta form an interval
of length twice the threshold factor. Integrating the exponential
in E first replaces the shell by a one-dimensional momentum integral.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real MassProfile

def layer (r m : ℝ) (z : ℝ × ℝ) :=
  (Ioi (radius m z.1)).indicator (fun E => exp (-r * E)) z.2

def ray (r m p : ℝ) := exp (-r * radius m p) / r

variable {m r E : ℝ}

theorem ray_integrable (h : 0 < r) (m : ℝ) : Integrable (ray r m) := by
  apply integrable_even (fun x => by rw [ray,ray,even])
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) 0).div_const r).mono'
    (by unfold ray radius; fun_prop)
  filter_upwards with p
  rw [ray,Real.norm_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ h.le
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    ((time_le p m).trans_eq (comm p m)) (neg_nonpos.mpr h.le))

theorem layer_measurable (r m : ℝ) : Measurable (layer r m) := by
  have a : MeasurableSet {z : ℝ × ℝ | radius m z.1 < z.2} :=
    measurableSet_lt (by unfold radius; fun_prop) measurable_snd
  exact (show Measurable (fun z : ℝ × ℝ => exp (-r * z.2)) by fun_prop).indicator a

theorem layer_right (m : ℝ) (h : 0 < r) (p : ℝ) :
    IntegrableOn (fun E => layer r m (p,E)) (Ioi m) ∧
    (∫ E in Ioi m, layer r m (p,E)) = ray r m p := by
  have e := Ioi_subset_Ioi (time_le m p)
  constructor
  · exact ((integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) (radius m p))).integrableOn
  change (∫ E in Ioi m, (Ioi (radius m p)).indicator (fun E => exp (-r * E)) E) = _
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr e,integral_exp_mul_Ioi (neg_lt_zero.mpr h),neg_div_neg_eq,ray]

theorem cross_section (a : 0 ≤ m) (u : m < E) (p : ℝ) :
    radius m p < E ↔ p ∈ Ioo (-√(E^2-m^2)) (√(E^2-m^2)) := by
  have h := a.trans_lt u
  have v := sub_pos.mpr ((sq_lt_sq₀ a h.le).mpr u)
  rw [radius,Real.sqrt_lt (by positivity) h.le,mem_Ioo,← abs_lt,← sq_lt_sq₀
    (abs_nonneg p) (Real.sqrt_nonneg _),sq_abs,Real.sq_sqrt v.le]
  constructor <;> intro k <;> linarith

theorem layer_left (a : 0 ≤ m) (u : m < E) (r : ℝ) :
    (∫ p, layer r m (p,E)) = 2 * shell r m E := by
  let w := √(E^2-m^2)
  have e (p : ℝ) : layer r m (p,E) = (Ioo (-w) w).indicator (fun _ => exp (-r*E)) p := by
    simp only [layer,indicator,mem_Ioi,cross_section a u,w]
  simp_rw [e]
  rw [integral_indicator measurableSet_Ioo,setIntegral_const,Real.volume_real_Ioo,
    max_eq_left (by have : 0 ≤ w := Real.sqrt_nonneg _; linarith),smul_eq_mul,shell]
  unfold w
  ring

theorem ray_eq (a : 0 ≤ m) (h : 0 < r) :
    (∫ p, ray r m p) = 2 * kernel r m := by
  have n (z : ℝ × ℝ) : 0 ≤ layer r m z := indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have k := swap (ν := volume.restrict (Ioi m)) (layer_measurable r m) n
    (ray_integrable h m) (ae_of_all _ (layer_right m h))
  rw [← k.2,kernel,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ u => layer_left a u r

end
end Theory.RadialTrace
