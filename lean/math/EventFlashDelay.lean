import math.EventFlashReceiver

/-!
# Arrival gaps for a light flash

The difference between two consecutive arrival times is strictly
between quantities computed at the corresponding two impact
parameters. These bounds join at a limit determined by the optical
peak and the angular speed of the receiver.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Filter Topology

def lap (d : ℝ) (n : ℕ) := d + 2*π*n

theorem lap_step (d : ℝ) (n : ℕ) : lap d (n+1) = lap d n + 2*π := by
  simp only [lap,Nat.cast_add,Nat.cast_one]
  ring

theorem lap_nonneg {d : ℝ} (h : 0 ≤ d) (n : ℕ) : 0 ≤ lap d n := by unfold lap; positivity

namespace Receiver
variable {G : Exterior} (R : Receiver G) {u v d : ℝ}

def boundAt (u : ℝ) := u/(1-R.Ω*u) * (2*π)
def interval (d : ℝ) := R.arrival (d+2*π) - R.arrival d
def gap (d : ℝ) (n : ℕ) := R.arrival (lap d (n+1)) - R.arrival (lap d n)

theorem interval_bounds (h : 0 ≤ d) :
    R.boundAt (R.impact d) < R.interval d ∧
    R.interval d < R.boundAt (R.impact (d+2*π)) := by
  have e : d < d + 2*π := by linarith only [pi_pos]
  have m := h.trans e.le
  have a := R.valid h
  have b := R.valid m
  obtain ⟨_,c,g⟩ := R.comparison a b (R.increasing h e)
  have k : R.bend (R.impact (d+2*π)) - R.bend (R.impact d) =
      2*π + R.Ω*R.interval d := by
    have y := R.solves m
    have z := R.solves h
    rw [phase] at y z
    rw [interval,arrival,arrival]
    linarith only [y,z]
  rw [k] at c g
  rw [boundAt,boundAt,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_lt_iff₀ (R.denom a.1 a.2.le),lt_div_iff₀ (R.denom b.1 b.2.le)]
  unfold interval arrival at *
  constructor <;> linarith only [c,g]

theorem interval_pos (h : 0 ≤ d) : 0 < R.interval d := by
  have a := R.valid h
  exact lt_of_le_of_lt (mul_nonneg (div_nonneg a.1 (R.denom a.1 a.2.le).le)
    (by positivity)) (R.interval_bounds h).1

theorem impact_limit : Tendsto R.impact atTop (𝓝 (limit G)) := by
  refine tendsto_order.2 ⟨fun x p => ?_,fun y p => ?_⟩
  · filter_upwards [eventually_ge_atTop 0,eventually_gt_atTop (R.phase x)] with d h k
    rcases lt_or_ge x 0 with l|l
    · exact l.trans_le (R.valid h).1
    apply (R.strict.lt_iff_lt ⟨l,p⟩ (R.valid h)).mp
    rwa [R.solves h]
  · filter_upwards [eventually_ge_atTop 0] using fun _ h => (R.valid h).2.trans p

theorem bound_limit : Tendsto (fun d => R.boundAt (R.impact d)) atTop
    (𝓝 (2*π/(√(G.A G.p)-R.Ω))) := by
  have b : R.boundAt (limit G) = 2*π/(√(G.A G.p)-R.Ω) := by
    have w := sqrt_pos.mpr (G.rising _ G.hp.le)
    have t := sub_pos.mpr R.slower
    rw [boundAt,limit,show 1-R.Ω*(√(G.A G.p))⁻¹ = (√(G.A G.p)-R.Ω)/√(G.A G.p) by
      rw [sub_div,div_self w.ne',div_eq_mul_inv]]
    field_simp
  rw [← b]
  have m := R.impact_limit
  exact (m.div (tendsto_const_nhds.sub (m.const_mul _))
    (R.denom (limit_pos _).le le_rfl).ne').mul_const _

theorem interval_limit : Tendsto R.interval atTop (𝓝 (2*π/(√(G.A G.p)-R.Ω))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' R.bound_limit
    (R.bound_limit.comp (tendsto_atTop_add_const_right atTop (2*π) tendsto_id))
  · filter_upwards [eventually_ge_atTop 0] using fun _ h => (R.interval_bounds h).1.le
  · filter_upwards [eventually_ge_atTop 0] using fun _ h => (R.interval_bounds h).2.le

theorem gap_eq (d : ℝ) (n : ℕ) : R.gap d n = R.interval (lap d n) := by
  rw [gap,lap_step,interval]

theorem gap_increases (h : 0 ≤ d) : StrictMono (R.gap d) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [R.gap_eq,R.gap_eq]
  have m := (R.interval_bounds (lap_nonneg h (n+1))).1
  rw [lap_step] at m ⊢
  exact (R.interval_bounds (lap_nonneg h n)).2.trans m

theorem gap_limit (d : ℝ) :
    Tendsto (R.gap d) atTop (𝓝 (2*π/(√(G.A G.p)-R.Ω))) := by
  have j : Tendsto (lap d) atTop atTop := tendsto_atTop_add_const_left atTop d
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  simpa only [funext (R.gap_eq d)] using! R.interval_limit.comp j

end Receiver
end
end Theory.EventGeometry.Spherical.Optics
