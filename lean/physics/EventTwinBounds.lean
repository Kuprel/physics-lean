import physics.EventTwinClock

/-!
# Separating two exteriors with identical single-orbit clocks

Bound the horizon by the signs of F on either side of its zero.
Bound the peak of F(x)/x below by a single value and above by a
supporting line, without solving the photon equation numerically.
-/
namespace Theory.EventGeometry.Spherical.Twin
noncomputable section
open Real Set Filter Topology

theorem normalized : Tendsto model.F atTop (𝓝 1) := by
  have t : Tendsto coordinate atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (show (0:ℝ) < 27 by norm_num))
  have v : Tendsto (fun x => 1 - 144/(64*coordinate x)) atTop (𝓝 1) := by
    have g := tendsto_const_nhds (x:=(1:ℝ)) |>.sub
      ((tendsto_const_nhds (x:=(144:ℝ))).div_atTop
        (t.const_mul_atTop (by norm_num : (0:ℝ) < 64)))
    simpa using g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' v tendsto_const_nhds
  · filter_upwards [t.eventually (eventually_gt_atTop 0)] with x k
    change 1 - _ ≤ f (coordinate x)
    generalize coordinate x = u at k ⊢
    unfold f
    field_simp
    linarith only [k]
  · filter_upwards [t.eventually (eventually_gt_atTop 0)] with x k
    exact bounded k

theorem horizon_range : 0.3067854 < H ∧ H < 0.3067855 := by
  have m : StrictMonoOn f (Ioi (0:ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun _ h => (first_param h).continuousAt.continuousWithinAt
    intro x h
    have k : 0 < x := interior_subset h
    rw [(first_param k).deriv]
    exact mul_pos (mul_pos (by norm_num) k) (rising k)
  apply And.intro
  · apply (m.lt_iff_lt (show (0:ℝ) < 0.3067854 by norm_num) hp).mp
    rw [inner.2]
    norm_num [f]
  · apply (m.lt_iff_lt hp (show (0:ℝ) < 0.3067855 by norm_num)).mp
    rw [inner.2]
    norm_num [f]

theorem fraction : 0.63529*vacuum.area < model.area ∧ model.area < 0.63530*vacuum.area := by
  have w := pow_lt_pow_left₀ horizon_range.1 (by norm_num) (by decide : 2 ≠ 0)
  have z := pow_lt_pow_left₀ horizon_range.2 hp.le (by decide : 2 ≠ 0)
  rw [vacuum_area]
  change 0.63529*(16*π) < 4*π*(27*H^2) ∧ 4*π*(27*H^2) < _
  constructor <;> linarith only [mul_lt_mul_of_pos_left w pi_pos,mul_lt_mul_of_pos_left z pi_pos,pi_pos]

theorem peak_range : 0.05416 ≤ model.A model.p ∧ model.A model.p ≤ 0.05417 := by
  have lo : 3 < model.p := by
    change 3 < 27*P^2
    nlinarith [peak.1.1]
  have v : model.h ≤ 27*0.457724^2 := by
    change 27*H^2 ≤ _
    nlinarith [inner.1.2,hp]
  have w : model.F (27*0.457724^2) = f 0.457724 := by
    change f (coordinate _) = _
    rw [coordinate_at (by norm_num : (0:ℝ) ≤ 0.457724)]
  have z : model.A (27*0.457724^2) = a 0.457724 := by
    change a (coordinate _) = _
    rw [coordinate_at (by norm_num : (0:ℝ) ≤ 0.457724)]
  constructor
  · apply le_trans _ (model.optical_maximum v).1
    rw [w]
    norm_num [f]
  · have k := model.support v model.hp.le
    rw [model.photon,Exterior.line,Exterior.Q,w,z] at k
    norm_num [f,a] at k
    apply (mul_le_mul_iff_right₀ model.p_pos).mp
    linarith only [lo,k]

end
end Theory.EventGeometry.Spherical.Twin
