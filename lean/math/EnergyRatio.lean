import math.EnergyScalar
import math.WilsonEnvelope

/-!
# Recovering the energy at large times

Use the logarithmic slope of the original energy in two applications
of the quotient rule for limits at infinity. The denominators are
positive primitives, so no assumption on the limiting rate is needed.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {F G : ℝ → ℝ} {n k : ℕ} {t s : ℝ}

theorem Decay.pos (d : Decay (n+2) F) (u : 0 < n) (p : 0 < t)
    (a : ∀ r, 0 < r → 0 < F r) : 0 < primitive F t := by
  have h : Ioi t ⊆ Function.support (fun r => r*F r) :=
    fun r b => (mul_pos (p.trans b) (a r (p.trans b))).ne'
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (d.integrable u p)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r b
    exact (mul_pos (p.trans b) (a r (p.trans b))).le
  rw [inter_eq_self_of_subset_right h,Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem Decay.weighted_zero (d : Decay n F) (u : k < n) :
    Tendsto (fun t => t^k*F t) atTop (𝓝 0) := by
  obtain ⟨C,b⟩ := d.bound 1 zero_lt_one
  have w := tendsto_const_nhds (x:=C) |>.div_atTop (tendsto_pow_atTop (α:=ℝ)
    (show n-k ≠ 0 by omega))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r h using mul_nonneg (by positivity) (d.nonneg _ h)
  filter_upwards [eventually_ge_atTop 1] with r h
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans_le h) _),mul_right_comm,← pow_add,
    Nat.add_sub_of_le u.le]
  exact b _ h

variable {A : Data}

theorem Sixth.pos (d : Sixth A) (p : 0 < t) : 0 < primitive A.Y t :=
  d.decay.pos (n:=4) (by decide) p A.pos

theorem Sixth.scalar_pos (d : Sixth A) (p : 0 < t) : 0 < scalar A t :=
  div_pos (d.first.pos (n:=2) (by decide) p (fun _ q => d.pos q)) (by norm_num)

theorem Sixth.once (d : Sixth A) :
    Tendsto (fun t => t*A.Y t / primitive A.Y t) atTop (𝓝 A.rate) := by
  have v := d.decay.weighted_zero (k:=1) (by decide)
  simp only [pow_one] at v
  have w := A.slope_limit.sub (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop tendsto_id)
  rw [sub_zero] at w
  refine HasDerivAt.lhopital_zero_atTop (f':=fun r => A.Y r-r*A.X r)
    (g':=fun r => -(r*A.Y r)) ?_ ?_ ?_ v (d.first.zero (by decide)) ?_
  · filter_upwards [eventually_gt_atTop 0] with r h
    refine ((hasDerivAt_id' r).mul (A.dy r h)).congr_deriv ?_
    ring
  · filter_upwards [eventually_gt_atTop 0] with r h using d.decay.diff (n:=4) (by decide) h
  · filter_upwards [eventually_gt_atTop 0] with r h using neg_ne_zero.mpr (mul_pos h (A.pos _ h)).ne'
  apply w.congr'
  filter_upwards [eventually_gt_atTop 0] with r h
  have z := A.pos r h
  simp only [id_eq]
  field_simp
  ring

theorem Sixth.twice (d : Sixth A) :
    Tendsto (fun t => t^2*A.Y t / primitive (primitive A.Y) t) atTop (𝓝 (A.rate^2)) := by
  have w := (A.slope_limit.sub (tendsto_const_nhds (x:=(2:ℝ)) |>.div_atTop tendsto_id)).mul d.once
  rw [sub_zero,← sq] at w
  refine HasDerivAt.lhopital_zero_atTop (f':=fun r => 2*r*A.Y r-r^2*A.X r)
    (g':=fun r => -(r*primitive A.Y r)) ?_ ?_ ?_
    (d.decay.weighted_zero (by decide)) (d.second.zero (by decide)) ?_
  · filter_upwards [eventually_gt_atTop 0] with r h
    refine (((hasDerivAt_id' r).pow 2).mul (A.dy r h)).congr_deriv ?_
    norm_num
    ring
  · filter_upwards [eventually_gt_atTop 0] with r h using d.first.diff (n:=2) (by decide) h
  · filter_upwards [eventually_gt_atTop 0] with r h using neg_ne_zero.mpr (mul_pos h (d.pos h)).ne'
  apply w.congr'
  filter_upwards [eventually_gt_atTop 0] with r h
  have z := A.pos r h
  have y := d.pos h
  simp only [id_eq]
  field_simp
  ring

theorem Sixth.ratio (d : Sixth A) :
    Tendsto (fun t => t^2*A.Y t / scalar A t) atTop (𝓝 (15*A.rate^2)) :=
  (d.twice.const_mul 15).congr fun _ => by rw [scalar]; ring

end
end Theory.RadialEnergy
