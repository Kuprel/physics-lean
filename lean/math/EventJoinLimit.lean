import math.EventSphericalSize

/-!
# Joins approaching the horizon with converging second derivatives

A twice differentiable lapse need not have continuous second
derivative. Apply the mean value theorem to its first derivative,
so the selected joins have convergent values, slopes and curvatures.
-/
namespace Theory.EventGeometry.Spherical.Exterior
noncomputable section
open Real Set Filter Topology
variable (G : Exterior)

theorem joins :
    ∃ s : ℝ → ℝ, (∀ d > 0, s d ∈ Ioo G.h (G.h+d)) ∧
      Tendsto s (𝓝[>] 0) (𝓝 G.h) ∧
      Tendsto (fun d => G.F (s d)) (𝓝[>] 0) (𝓝 (G.F G.h)) ∧
      Tendsto (fun d => G.A (s d)) (𝓝[>] 0) (𝓝 (G.A G.h)) ∧
      Tendsto (fun d => G.J (s d)) (𝓝[>] 0) (𝓝 (G.J G.h)) := by
  have point (d : ℝ) : ∃ y, 0 < d →
      y ∈ Ioo G.h (G.h+d) ∧ G.J y = (G.A (G.h+d)-G.A G.h)/d := by
    by_cases z : 0 < d
    · obtain ⟨y,a,b⟩ := exists_hasDerivAt_eq_slope G.A G.J (lt_add_of_pos_right G.h z)
        (fun _ h => (G.second _ h.1).continuousAt.continuousWithinAt)
        (fun _ h => G.second _ h.1.le)
      exact ⟨y,fun _ => ⟨a,by simpa using b⟩⟩
    · exact ⟨G.h,fun h => (z h).elim⟩
  choose s h using point
  have r : Tendsto (fun d : ℝ => G.h + d) (𝓝[>] 0) (𝓝 G.h) :=
    by simpa using (tendsto_const_nhds (x:=G.h)).add (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  have b : Tendsto s (𝓝[>] 0) (𝓝 G.h) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    · filter_upwards [eventually_mem_nhdsWithin] with d hd
      exact (h d hd).1.1.le
    · filter_upwards [eventually_mem_nhdsWithin] with d hd
      exact (h d hd).1.2.le
  refine ⟨s,fun d u => (h d u).1,b,(G.first _ le_rfl).continuousAt.tendsto.comp b,
    (G.second _ le_rfl).continuousAt.tendsto.comp b,?_⟩
  apply (G.second _ le_rfl).tendsto_slope_zero_right.congr'
  filter_upwards [eventually_mem_nhdsWithin] with d hd
  simp only [(h d hd).2,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem near_horizon {s d : ℝ} (k : s ∈ Ioo G.h (G.h+d)) :
    0 < G.F s ∧ G.F s < d*G.A G.h := by
  obtain ⟨a,b⟩ := G.strict_support le_rfl k.1
  rw [line,Q,G.horizon] at a b
  constructor
  · linarith only [b,mul_pos (sub_pos.mpr k.1) (G.rising _ k.1.le)]
  · linarith only [a,mul_lt_mul_of_pos_right k.2 (G.rising _ le_rfl)]

end
end Theory.EventGeometry.Spherical.Exterior
