import FromAxioms.DiracSweep

/-!
# A spacelike cap in the causal diamond of a ball

A regularized distance and a primitive of a smooth step give graphs
whose slope stays strictly below one. The height can be prescribed
anywhere strictly between the past and future tips.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv

def ramp (δ z : ℝ) := ∫ r in (0:ℝ)..z, Real.smoothTransition (r/δ)

theorem ramp_deriv (δ z : ℝ) : HasDerivAt (ramp δ) (Real.smoothTransition (z/δ)) z := by
  have h := Real.smoothTransition.continuous.comp (continuous_id.div_const δ)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 z)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem ramp_reg (δ : ℝ) : ContDiff ℝ 1 (ramp δ) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun z => (ramp_deriv δ z).differentiableAt,
    (Real.smoothTransition.continuous.comp (continuous_id.div_const δ)).congr
      (fun z => (ramp_deriv δ z).deriv.symm)⟩

theorem ramp_zero {δ z : ℝ} (hd : 0 < δ) (hz : z ≤ 0) : ramp δ z = 0 := by
  have he : EqOn (fun r : ℝ => Real.smoothTransition (r/δ)) (fun _ => 0) (uIcc 0 z) := by
    rw [uIcc_comm,uIcc_of_le hz]
    exact fun r hr => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hr.2 hd.le)
  unfold ramp
  rw [intervalIntegral.integral_congr he]
  simp

theorem ramp_ge {δ z : ℝ} (hd : 0 < δ) (hz : δ ≤ z) : z - δ ≤ ramp δ z := by
  have h := Real.smoothTransition.continuous.comp (continuous_id.div_const δ)
  have he : EqOn (fun r : ℝ => Real.smoothTransition (r/δ)) (fun _ => 1) (uIcc δ z) := by
    rw [uIcc_of_le hz]
    exact fun r hr => Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr hr.1)
  have hp : 0 ≤ ramp δ δ := intervalIntegral.integral_nonneg hd.le
    fun _ _ => Real.smoothTransition.nonneg _
  have eq : ramp δ δ + (∫ r in δ..z, Real.smoothTransition (r/δ)) = ramp δ z :=
    intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul,mul_one] at eq
  linarith

def depth (c : X) (R δ : ℝ) (x : X) := R - Real.sqrt (‖x-c‖^2 + δ^2)

theorem depth_reg (c : X) (R : ℝ) {δ : ℝ} (hd : 0 < δ) : ContDiff ℝ 1 (depth c R δ) := by
  exact contDiff_const.sub ((((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)).add
    contDiff_const).sqrt (fun x => by dsimp; positivity))

theorem depth_le (c : X) (R δ : ℝ) (x : X) : depth c R δ x ≤ R - dist x c := by
  unfold depth
  rw [dist_eq_norm]
  exact sub_le_sub_left ((Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith [sq_nonneg δ])) R


theorem depth_slope (c : X) (R : ℝ) {δ : ℝ} (hd : 0 < δ) (x : X) :
    ‖fderiv ℝ (depth c R δ) x‖ ≤ 1 := by
  have hp : 0 < Real.sqrt (‖x-c‖^2 + δ^2) := by positivity
  have he := (((((hasFDerivAt_id x).sub_const c).norm_sq.add_const (δ^2)).sqrt
    (by change ‖x-c‖^2 + δ^2 ≠ 0; positivity)).const_sub R).fderiv
  change fderiv ℝ (depth c R δ) x = _ at he
  rw [he,norm_neg,norm_smul,Real.norm_of_nonneg (by positivity)]
  simp only [id_eq,ContinuousLinearMap.comp_id]
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  have hh := sub_le_sub_iff_left R |>.mp (depth_le c R δ x)
  rw [dist_eq_norm] at hh
  rw [two_smul,← two_smul ℝ,norm_smul]
  rw [innerSL_apply_norm]
  simpa using hh

def Spacelike (g : X → ℝ) := ∀ x, ‖fderiv ℝ g x‖ < 1

theorem cap {t R : ℝ} (c : X) (ht : |t| < R) :
    ∃ g : X → ℝ, ContDiff ℝ 1 g ∧ Spacelike g ∧ g c = t ∧
      ∀ x ∉ Metric.closedBall c R, g x = 0 := by
  let δ := (R-|t|)/3
  have hd : 0 < δ := by unfold δ; linarith
  have he : depth c R δ c = R - δ := by simp [depth,Real.sqrt_sq hd.le]
  let a := ramp δ (R-δ)
  have hlt : |t| < a := by
    have hle := ramp_ge hd (show δ ≤ R - δ by unfold δ; linarith [abs_nonneg t])
    exact lt_of_lt_of_le (by unfold δ; linarith) hle
  have ha := lt_of_le_of_lt (abs_nonneg t) hlt
  let b := t/a
  have hb : ‖b‖ < 1 := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ha,div_lt_one ha]
    exact hlt
  let g := fun x => b * ramp δ (depth c R δ x)
  refine ⟨g,contDiff_const.mul ((ramp_reg δ).comp (depth_reg c R hd)),?_,?_,?_⟩
  · intro x
    have hr := (ramp_deriv δ _).comp_hasFDerivAt x
      ((depth_reg c R hd).differentiable one_ne_zero x).hasFDerivAt
    have hf := (hr.const_smul b).fderiv
    change fderiv ℝ g x = _ at hf
    rw [hf,norm_smul,norm_smul]
    have hs (z : ℝ) : ‖Real.smoothTransition z‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (mul_le_one₀ (hs _) (norm_nonneg _) (depth_slope c R hd x))) hb
  · unfold g
    rw [he,mul_comm]
    exact mul_div_cancel₀ _ ha.ne'
  · intro x hx
    have hle := depth_le c R δ x
    rw [Metric.mem_closedBall,not_le] at hx
    simp [g,ramp_zero hd (show depth c R δ x ≤ 0 by linarith)]


end
end FromAxioms.DiracHamiltonian
