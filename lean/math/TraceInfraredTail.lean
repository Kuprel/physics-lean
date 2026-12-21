import math.TraceInfraredMoment

/-!
# Weighted time integrals of the line reading and the local correlation
-/
namespace Theory.TraceInfrared
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real LaplaceTests

variable {μ : Measure ℝ} {F L : ℝ → ℝ} {a b m s t : ℝ}

theorem cubic (r : Represents L μ) (z : μ {0} = 0)
    (h : IntegrableOn (fun m => (m^4)⁻¹) (Ioc 0 1) μ) (p : 0 < a) (q : 0 < b) :
    IntegrableOn (fun t => t^3*L (a*t)) (Ioi b) := by
  have y := (third r z h (half_pos p) (half_pos (mul_pos p q))).1
  refine (y.mono_set (Ioi_subset_Ioi q.le)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (continuousOn_id.pow 3).mul (r.positive.continuous.comp
      (continuousOn_const.mul continuousOn_id) ?_)
    exact fun _ e => mul_pos p (q.trans e)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t e
  have v := q.trans (mem_Ioi.mp e)
  have j := mul_pos p v
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (r.positive.nonneg _ j))]
  have u := mul_lt_mul_of_pos_left (mem_Ioi.mp e) p
  exact mul_le_mul_of_nonneg_left (r.positive.antitone (show 0 < a/2*t+a*b/2 by positivity)
    j (by linarith)) (by positivity)

theorem fifth (r : Represents L μ) (z : μ {0} = 0)
    (h : IntegrableOn (fun m => (m^4)⁻¹) (Ioc 0 1) μ) (d : MassUV.Law F μ)
    (q : 0 < b) : IntegrableOn (fun t => t^5 * F t) (Ioi b) := by
  have e := RadialTrace.mixture_positive r.support d.integrable
  have a : ∀ t > 0, RadialTrace.mixture μ t = F t := fun t p => (d.value t p).symm
  have f := e.congr a
  refine ((cubic r z h (show 0 < (1:ℝ)/2 by norm_num) q).const_mul 2).mono' ?_ ?_
  · exact ((continuousOn_id.pow 5).mul
      (f.continuous.mono (Ioi_subset_Ioi q.le))).aestronglyMeasurable measurableSet_Ioi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t k
  have p := q.trans (mem_Ioi.mp k)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (f.nonneg _ p)),← a t p]
  refine (mul_le_mul_of_nonneg_left (RadialTrace.mixture_le r p)
    (show 0 ≤ t^5 by positivity)).trans_eq ?_
  rw [show (1:ℝ)/2*t = t/2 by ring]
  field_simp

end
end Theory.TraceInfrared
