import math.EventCriticalAction
import math.EventRadialResponse

/-!
# A finite intercept for arbitrarily late arrivals

A line evaluated at the critical impact parameter lies between
its value at its own point of contact and the limiting action.
This avoids any subtraction of divergent integrals at the peak.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Filter Topology Optics

variable {G : Exterior} (U : Factor G) (F : Flash G) {u : ℝ}

def interceptAt (u : ℝ) :=
  Optics.limit G*U.bend F u - (U.duration F u-U.duration F 0)

theorem action_limit : Tendsto (fun x => U.action F (U.ray F x)) atTop
    (𝓝 (U.action F (Optics.limit G))) := by
  have a : Tendsto (U.ray F) atTop (𝓝[Icc 0 (Optics.limit G)] (Optics.limit G)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(U.counter F).impact_limit,?_⟩
    filter_upwards [eventually_ge_atTop 0] using fun _ b =>
      Ico_subset_Icc_self ((U.counter F).valid b)
  exact ((U.continuous_action F) _ ⟨(limit_pos G).le,le_rfl⟩).tendsto.comp a

theorem intercept_bounds (v : Valid G u) :
    U.action F u ≤ U.interceptAt F u ∧
    U.interceptAt F u ≤ U.action F (Optics.limit G) := by
  constructor
  · rw [U.action_eq F v,interceptAt]
    apply sub_le_sub_right
    apply mul_le_mul_of_nonneg_right v.2.le
    rcases v.1.eq_or_lt with k|k
    · rw [← k,U.straight]
    have w := (U.comparison F (zero_valid _) v k).1
    rw [U.straight,sub_zero] at w
    exact w.le
  · have l : Tendsto (U.ray F) atTop (𝓝 (Optics.limit G)) := (U.counter F).impact_limit
    apply le_of_tendsto_of_tendsto
      ((l.mul_const (U.bend F u)).sub_const (U.duration F u-U.duration F 0)) (U.action_limit F)
    filter_upwards [eventually_ge_atTop 0,l.eventually (lt_mem_nhds v.2)] with x k b
    have y : Valid G (U.ray F x) := (U.counter F).valid k
    rw [U.action_eq F y]
    linarith only [U.support F y v b.ne']

theorem intercept_limit : Tendsto (fun x => U.interceptAt F (U.ray F x)) atTop
    (𝓝 (U.action F (Optics.limit G))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (U.action_limit F) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 0] using fun _ k =>
      (U.intercept_bounds F ((U.counter F).valid k)).1
  · filter_upwards [eventually_ge_atTop 0] using fun _ k =>
      (U.intercept_bounds F ((U.counter F).valid k)).2

end
end Theory.EventGeometry.Spherical.Radial.Factor
