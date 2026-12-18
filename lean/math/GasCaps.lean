import math.GasDynamics

/-!
# Volumes cut out by a range of direction cosines
-/
namespace Theory.TestGas
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
noncomputable section

/-- A solid ball intersected with a cone about its first axis. -/
def cap (R u : ℝ) := {p : Momentum | energy p ≤ R ∧ u * energy p ≤ p.1}

theorem cap_measurable (R u : ℝ) : MeasurableSet (cap R u) :=
  (measurableSet_le energy_continuous.measurable measurable_const).inter
    (measurableSet_le (measurable_const.mul energy_continuous.measurable) measurable_fst)

theorem disk {x b : ℝ} (hx : 0 ≤ x) (hb : x ≤ b) :
    volume {z : ℂ | energy (x,z) ≤ b} = ENNReal.ofReal ((b^2 - x^2) * π) := by
  have h : 0 ≤ b^2 - x^2 := sub_nonneg.mpr ((sq_le_sq₀ hx (hx.trans hb)).mpr hb)
  have e : {z : ℂ | energy (x,z) ≤ b} = Metric.closedBall 0 (√(b^2-x^2)) := by
    ext z
    rw [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) h,
      ← sq_le_sq₀ (energy_nonneg _) (hx.trans hb), energy_sq]
    dsimp
    constructor <;> intro <;> linarith
  rw [e, Complex.volume_closedBall, ← ENNReal.ofReal_pow (sqrt_nonneg _),
    sq_sqrt h, ENNReal.ofReal_mul h]
  simp [← NNReal.coe_real_pi]

def innerArea (u x : ℝ) : ℝ := ((x/u)^2-x^2)*π
def outerArea (R x : ℝ) : ℝ := (R^2-x^2)*π

theorem cap_slice {R u : ℝ} (hR : 0 < R) (hu : u ∈ Icc (0:ℝ) 1) (x : ℝ) :
    volume (Prod.mk x ⁻¹' cap R u) =
      (Ico 0 (u*R)).indicator (fun s => ENNReal.ofReal (innerArea u s)) x +
      (Icc (u*R) R).indicator (fun s => ENNReal.ofReal (outerArea R s)) x := by
  rcases hu with ⟨u0,u1⟩
  by_cases hx : x ∈ Ico 0 (u*R)
  · have up : 0 < u := pos_of_mul_pos_left (hx.1.trans_lt hx.2) hR.le
    have h : x/u ≤ R := (div_le_iff₀ up).mpr (by rw [mul_comm]; exact hx.2.le)
    have hb : x ≤ x/u := (le_div_iff₀ up).mpr (mul_le_of_le_one_right hx.1 u1)
    have e : Prod.mk x ⁻¹' cap R u = {z : ℂ | energy (x,z) ≤ x/u} := by
      ext z
      change energy (x,z) ≤ R ∧ u * energy (x,z) ≤ x ↔ _
      rw [mem_ofPred_eq, le_div_iff₀ up, mul_comm u]
      exact ⟨And.right, fun H => ⟨((le_div_iff₀ up).mpr H).trans h, H⟩⟩
    rw [e, disk hx.1 hb, indicator_of_mem hx, indicator_of_notMem (show x ∉ Icc (u*R) R from
      fun m => (not_le.mpr hx.2) m.1), add_zero]
    rfl
  rw [indicator_of_notMem hx, zero_add]
  by_cases hy : x ∈ Icc (u*R) R
  · have e : Prod.mk x ⁻¹' cap R u = {z : ℂ | energy (x,z) ≤ R} := by
      ext z
      exact ⟨And.left, fun m => ⟨m, (mul_le_mul_of_nonneg_left m u0).trans hy.1⟩⟩
    rw [e, disk ((mul_nonneg u0 hR.le).trans hy.1) hy.2, indicator_of_mem hy]
    rfl
  rw [indicator_of_notMem hy, show Prod.mk x ⁻¹' cap R u = ∅ by
    apply eq_empty_of_forall_notMem
    intro z m
    change energy (x,z) ≤ R ∧ u * energy (x,z) ≤ x at m
    have h0 := (mul_nonneg u0 (energy_nonneg _)).trans m.2
    have hxR : x ≤ R := by
      refine le_trans ?_ m.1
      exact (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ‖z‖)) :
        x ≤ √(x^2 + ‖z‖^2))
    exact hy ⟨le_of_not_gt (fun h => hx ⟨h0,h⟩),hxR⟩, measure_empty]
theorem slices_integral {R u : ℝ} (hR : 0 < R) (hu : u ∈ Icc (0:ℝ) 1) :
    (∫ x in Ico 0 (u*R), innerArea u x) + (∫ x in Icc (u*R) R, outerArea R x) =
      2 * π * R^3 * (1-u) / 3 := by
  have e : innerArea u = fun x => x^2 * (((u^2)⁻¹-1)*π) := by
    ext x
    unfold innerArea
    rw [div_pow, div_eq_mul_inv]
    ring
  rw [integral_Ico_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (mul_nonneg hu.1 hR.le),
    ← intervalIntegral.integral_of_le (mul_le_of_le_one_left hR.le hu.2),
    e, intervalIntegral.integral_mul_const, integral_pow]
  unfold outerArea
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
    intervalIntegrable_const (by exact (continuous_id.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  norm_num
  by_cases h : u = 0
  · subst u; simp; ring
  field_simp
  ring

/-- A cap occupies a fraction (1-u)/2 of the ball, independently of its radius. -/
theorem cap_volume {R u : ℝ} (hR : 0 < R) (hu : u ∈ Icc (0:ℝ) 1) :
    volume (cap R u) = ENNReal.ofReal (2 * π * R^3 * (1-u) / 3) := by
  have ci : Continuous (innerArea u) := by
    unfold innerArea
    exact (((continuous_id.div_const u).pow 2).sub (continuous_id.pow 2)).mul continuous_const
  have co : Continuous (outerArea R) := by unfold outerArea; fun_prop
  have hi : 0 ≤ᵐ[volume.restrict (Ico 0 (u*R))] innerArea u := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    have up : 0 < u := pos_of_mul_pos_left (hx.1.trans_lt hx.2) hR.le
    have hb : x ≤ x/u := (le_div_iff₀ up).mpr (mul_le_of_le_one_right hx.1 hu.2)
    exact mul_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hx.1 (hx.1.trans hb)).mpr hb)) pi_pos.le
  have ho : 0 ≤ᵐ[volume.restrict (Icc (u*R) R)] outerArea R := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have h0 := (mul_nonneg hu.1 hR.le).trans hx.1
    exact mul_nonneg (sub_nonneg.mpr ((sq_le_sq₀ h0 hR.le).mpr hx.2)) pi_pos.le
  rw [Measure.volume_eq_prod, Measure.prod_apply (cap_measurable _ _)]
  simp_rw [cap_slice hR hu]
  rw [lintegral_add_left ((ci.measurable.ennreal_ofReal).indicator measurableSet_Ico),
    lintegral_indicator measurableSet_Ico, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (ci.integrableOn_Icc.mono_set Ico_subset_Icc_self) hi,
    ← ofReal_integral_eq_lintegral_ofReal co.integrableOn_Icc ho,
    ← ENNReal.ofReal_add (integral_nonneg_of_ae hi) (integral_nonneg_of_ae ho),
    slices_integral hR hu]


end
end Theory.TestGas
