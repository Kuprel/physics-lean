import math.EventVerticalLabel

/-!
# Physical radius as a function of the label

The logarithmic derivative of the radius involves just the slope
of the label against log squared radius. This is the step that will
let the clock tables determine ratios before an overall scale is fixed.
-/
namespace Theory.EventGeometry.Spherical.Exterior
noncomputable section
open Real Set Filter Topology

variable (G : Exterior) {x t : ℝ}

def orbitAt (t : ℝ) := √(G.inverseLabel t)
def reference := G.orbitAt 1

theorem beyond_photon (v : 0 < t) : √G.p < G.orbitAt t :=
  sqrt_lt_sqrt G.p_pos.le (G.inverse_values v).1

theorem orbit_pos (v : 0 < t) : 0 < G.orbitAt t :=
  (sqrt_pos.mpr G.p_pos).trans (G.beyond_photon v)

theorem ref_pos : 0 < G.reference := G.orbit_pos one_pos

theorem orbit_sq (v : 0 < t) : G.orbitAt t ^ 2 = G.inverseLabel t :=
  sq_sqrt (G.p_pos.trans (G.inverse_values v).1).le

theorem orbit_at (b : G.p < x) : G.orbitAt (G.label x) = √x := by rw [orbitAt,G.at_label b]

theorem orbit_deriv (v : 0 < t) :
    HasDerivAt G.orbitAt (G.orbitAt t / (2*G.speed t)) t := by
  have a := (G.inverse_values v).1.le
  have p := G.orbit_pos v
  have q := G.grad_pos a
  apply ((G.inverse_deriv v).sqrt (G.p_pos.trans_le a).ne').congr_deriv
  change _ / (2 * G.orbitAt t) = _
  rw [speed]
  have m := G.orbit_sq v
  have w : 0 < G.inverseLabel t := G.p_pos.trans_le a
  field_simp
  all_goals nlinarith only [m]

theorem log_deriv (v : 0 < t) :
    HasDerivAt (fun u => log (G.orbitAt u)) (2*G.speed t)⁻¹ t := by
  have p := G.orbit_pos v
  apply ((G.orbit_deriv v).log p.ne').congr_deriv
  have w := G.speed_pos v
  field_simp

theorem unbounded : Tendsto G.orbitAt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let x := max (G.p+1) (b^2)
  have a : G.p < x := (lt_add_one _).trans_le (le_max_left _ _)
  filter_upwards [eventually_gt_atTop (G.label x)] with t u
  have v := (G.label_pos a).trans u
  have g := G.inverse_values v
  have k := (G.labels.lt_iff_lt a.le g.1.le).mp (show G.label x < G.label (G.inverseLabel t) by rwa [g.2])
  have m := sqrt_le_sqrt ((show b^2 ≤ x from le_max_right _ _).trans k.le)
  rw [sqrt_sq_eq_abs] at m
  exact (le_abs_self b).trans m

end
end Theory.EventGeometry.Spherical.Exterior
