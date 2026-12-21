import math.EnergyTail
import math.AbelRadius

/-!
# Positive radial primitives and their derivatives

Each primitive lowers the decay power by two. Its derivative
recovers the original radial profile with a factor of distance.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {F G : ℝ → ℝ} {n k : ℕ} {t s : ℝ}

theorem Decay.diff (d : Decay (n+2) F) (u : 0 < n) (p : 0 < t) :
    HasDerivAt (primitive F) (-(t*F t)) t := by
  have c : ContinuousOn (fun r => r*F r) (Ioi 0) :=
    fun r y => (continuousAt_id.mul (d.cont _ y)).continuousWithinAt
  have a : HasDerivAt (fun s => ∫ r in t..s, r*F r) (t*F t) t :=
    intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl)
      (c.stronglyMeasurableAtFilter isOpen_Ioi _ p)
      (c.continuousAt (isOpen_Ioi.mem_nhds p))
  apply (a.const_sub (primitive F t)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds p] with s q
  exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi
    (d.integrable u p) (d.integrable u q))

theorem Decay.primitive_nonneg (d : Decay n F) (p : 0 < t) :
    0 ≤ primitive F t :=
  setIntegral_nonneg measurableSet_Ioi fun _ h =>
    mul_nonneg (p.trans h).le (d.nonneg _ (p.trans h))

theorem Decay.down (d : Decay (n+2) F) (u : 0 < n) : Decay n (primitive F) := by
  refine ⟨fun _ p => (d.diff u p).continuousAt,fun _ p => d.primitive_nonneg p,?_⟩
  intro t p
  obtain ⟨C,b⟩ := d.majorant p
  refine ⟨C/n,fun s v => ?_⟩
  have q := p.trans_le v
  obtain ⟨i,j⟩ := power_finite q u C
  rw [mul_comm,← le_div_iff₀ (pow_pos q _),← j]
  refine integral_mono_ae (d.integrable u q) i ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r h
  exact (le_abs_self _).trans (b r (v.trans (mem_Ioi.mp h).le))

theorem Decay.anti (d : Decay (n+2) F) (u : 0 < n) :
    AntitoneOn (primitive F) (Ioi 0) := by
  intro t p s _ v
  refine setIntegral_mono_set (d.integrable u p) ?_ (Eventually.of_forall (Ioi_subset_Ioi v))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r h
  have q : 0 < r := lt_trans p h
  exact mul_nonneg q.le (d.nonneg _ q)

theorem Decay.zero (d : Decay n F) (u : 0 < n) : Tendsto F atTop (𝓝 0) := by
  obtain ⟨C,b⟩ := d.bound 1 zero_lt_one
  have w := tendsto_const_nhds (x:=C) |>.div_atTop (tendsto_pow_atTop (α:=ℝ) u.ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r h using d.nonneg _ h
  filter_upwards [eventually_ge_atTop 1] with r h
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans_le h) _),mul_comm]
  exact b _ h

theorem Decay.profile (d : Decay n F) (u : 0 < n) (v : AntitoneOn F (Ioi 0)) :
    RadialTrace.Profile F :=
  ⟨fun _ p => (d.cont _ p).continuousWithinAt,d.nonneg,v,d.zero u⟩

end
end Theory.RadialEnergy
