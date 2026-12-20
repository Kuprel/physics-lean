import math.EventGateSlope
import math.EventFlashFinite

/-!
# A finite offset in a late winding

At large winding the arrival difference for any fixed initial
angular offset is asymptotically linear in that offset. This
recovers an offset-dependent time difference by telescoping
observed intervals. No absolute arrival time is required.
-/
namespace Theory.EventGeometry.Spherical.Optics.Receiver
noncomputable section
open Real Set Filter Topology

variable {G : Exterior} (R : Receiver G) {d t : ℝ}

theorem stretch (a : 0 ≤ d) (h : 0 < t) :
    R.boundAt (R.impact d)*(t/(2*π)) < R.arrival (d+t)-R.arrival d ∧
    R.arrival (d+t)-R.arrival d < R.boundAt (R.impact (d+t))*(t/(2*π)) := by
  have b := R.valid a
  have c := R.valid (add_nonneg a h.le)
  obtain ⟨_,u,v⟩ := R.comparison b c (R.increasing a (lt_add_of_pos_right _ h))
  have e : R.bend (R.impact (d+t)) - R.bend (R.impact d) =
      t+R.Ω*(R.arrival (d+t)-R.arrival d) := by
    have i := R.solves a
    have j := R.solves (add_nonneg a h.le)
    rw [phase] at i j
    rw [arrival,arrival]
    linarith only [i,j]
  rw [e] at u v
  have z (x : ℝ) : R.boundAt x*(t/(2*π)) = x*t/(1-R.Ω*x) := by
    rw [boundAt,mul_assoc,mul_div_cancel₀ _ (by positivity : 2*π ≠ 0),div_mul_eq_mul_div]
  rw [z,z,div_lt_iff₀ (R.denom b.1 b.2.le),lt_div_iff₀ (R.denom c.1 c.2.le)]
  unfold arrival at *
  constructor <;> linarith only [u,v]

theorem offset_limit (h : 0 < t) :
    Tendsto (fun s => R.arrival (s+t)-R.arrival s) atTop
      (𝓝 (t/(√(G.A G.p)-R.Ω))) := by
  rw [show t/(√(G.A G.p)-R.Ω) = 2*π/(√(G.A G.p)-R.Ω)*(t/(2*π)) by
    rw [div_mul_div_comm,mul_comm _ t,mul_div_mul_right _ _ (by positivity : 2*π ≠ 0)]]
  have l := R.bound_limit.mul_const (t/(2*π))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l
    (l.comp (tendsto_atTop_add_const_right atTop t tendsto_id))
  · filter_upwards [eventually_ge_atTop 0] using fun _ b => (R.stretch b h).1.le
  · filter_upwards [eventually_ge_atTop 0] using fun _ b => (R.stretch b h).2.le

theorem sum_gaps (d : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, R.gap d i = R.arrival (lap d n) - R.arrival d := by
  induction n with
  | zero => simp [lap]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,gap]
    ring

theorem shift_limit (h : 0 < t) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (R.gap t i-R.gap 0 i)) atTop
      (𝓝 (t/(√(G.A G.p)-R.Ω) - (R.arrival t-R.duration 0))) := by
  have k : Tendsto (lap 0) atTop atTop := tendsto_atTop_add_const_left atTop 0
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  apply (((R.offset_limit h).comp k).sub_const (R.arrival t-R.duration 0)).congr'
  filter_upwards with n
  have e : lap 0 n+t = lap t n := by rw [lap,lap]; ring
  rw [Function.comp_apply,e,Finset.sum_sub_distrib,R.sum_gaps,R.sum_gaps,
    show R.arrival 0 = R.duration 0 by rw [arrival,impact_zero]]
  ring

theorem impact_small : Tendsto R.impact (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro y b
    filter_upwards [eventually_mem_nhdsWithin] with s k
    exact b.trans (R.impact_pos k)
  · intro y b
    obtain ⟨x,p,e⟩ := exists_between (lt_min b (limit_pos G))
    have k : Valid G x := ⟨p.le,(lt_min_iff.mp e).2⟩
    have v := R.strict (zero_valid _) k p
    rw [R.phase_zero] at v
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds v).filter_mono nhdsWithin_le_nhds] with s l w
    have u : 0 < s := l
    have j : R.impact s < x := by
      rw [← R.strict.lt_iff_lt (R.valid u.le) k,R.solves u.le]
      exact w
    exact j.trans (lt_min_iff.mp e).1

end
end Theory.EventGeometry.Spherical.Optics.Receiver
