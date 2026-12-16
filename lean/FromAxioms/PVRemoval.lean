import FromAxioms.QEDCounterterms

/-!
# Removing the regulator after a common zero-momentum subtraction

Uniformly in the regulator, each shifted log difference is bounded
by the corresponding unshifted difference. This gives an integrable
majorant on the entire parameter interval, including both endpoints.
-/
namespace FromAxioms.QEDLoop
noncomputable section
open Real MeasureTheory Set Filter Topology

def delta (M D R : ℝ) := log (D+R) - log (M+R)

theorem delta_bound {M D R : ℝ} (hm : 0 < M) (hd : M ≤ D) (hr : 0 ≤ R) :
    0 ≤ delta M D R ∧ delta M D R ≤ log D - log M := by
  have hd' := hm.trans_le hd
  unfold delta
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log (by positivity) (add_le_add_left hd R))
  rw [← log_div (by positivity) (by positivity),← log_div hd'.ne' hm.ne']
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) hm]
  nlinarith [mul_le_mul_of_nonneg_right hd hr]

theorem delta_zero {M D : ℝ} (hm : 0 < M) (hd : M ≤ D) :
    Tendsto (delta M D) atTop (𝓝 0) := by
  refine (log_shift (hm.trans_le hd) hm).congr (fun R => ?_)
  rw [delta,add_comm R D,add_comm R M]

def regulator (closed : Bool) (D R : ℝ) := if closed then pvLog D R else openLog D R

theorem bound (c : Bool) {M D R : ℝ} (hm : 0 < M) (hd : M ≤ D) (hr : 0 ≤ R) :
    |regulator c D R - regulator c M R| ≤ 3 * (log D - log M) := by
  obtain ⟨h₁,h₂⟩ := delta_bound hm hd hr
  obtain ⟨h₃,h₄⟩ := delta_bound hm hd (R := 2*R) (by positivity)
  unfold delta at *
  cases c <;> simp only [regulator,Bool.false_eq_true,if_false,if_true,pvLog,openLog] <;>
    rw [abs_le] <;> constructor <;> linarith

theorem pointwise (c : Bool) {M D : ℝ} (hm : 0 < M) (hd : M ≤ D) :
    Tendsto (fun R => regulator c D R - regulator c M R) atTop (𝓝 (log M - log D)) := by
  have h := delta_zero hm hd
  have ht : Tendsto (fun R : ℝ => 2*R) atTop atTop :=
    tendsto_atTop_mono' _ (by filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; exact show x ≤ 2*x by linarith)
      tendsto_id
  cases c
  · have he := h.add (tendsto_const_nhds (x := log M - log D))
    rw [zero_add] at he
    exact he.congr (fun R => by simp [delta,regulator,openLog]; ring)
  · have he := ((h.const_mul 2).sub (h.comp ht)).add (tendsto_const_nhds (x := log M - log D))
    rw [mul_zero,sub_zero,zero_add] at he
    exact he.congr (fun R => by simp [delta,regulator,pvLog]; ring)


variable {M : ℝ} {D w : ℝ → ℝ}

theorem regular_cont (c : Bool) (hm : 0 < M) (hd : Continuous D)
    (hD : ∀ x ∈ Icc (0:ℝ) 1, M ≤ D x) {R : ℝ} (hr : 0 ≤ R) :
    ContinuousOn (fun x => regulator c (D x) R) (uIcc (0:ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  have h₁ := hd.continuousOn.log (fun x hx => (hm.trans_le (hD x hx)).ne')
  have h₂ (a : ℝ) (ha : 0 ≤ a) : ContinuousOn (fun x => log (D x + a)) (Icc (0:ℝ) 1) :=
    (hd.add continuous_const).continuousOn.log (fun x hx =>
      (add_pos_of_pos_of_nonneg (hm.trans_le (hD x hx)) ha).ne')
  cases c
  · exact (h₂ _ hr).sub h₁
  · exact ((continuousOn_const.mul (h₂ _ hr)).sub (h₂ (2*R) (by positivity))).sub h₁

theorem removal (c : Bool) (hm : 0 < M) (hd : Continuous D) (hw : Continuous w)
    (hD : ∀ x ∈ Icc (0:ℝ) 1, M ≤ D x) :
    Tendsto (fun R => ∫ x in (0:ℝ)..1, w x * (regulator c (D x) R - regulator c M R)) atTop
      (𝓝 (∫ x in (0:ℝ)..1, w x * (log M - log (D x)))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => |w x| * (3 * (log (D x) - log M)))
  · filter_upwards [eventually_ge_atTop 0] with R hr
    exact ((hw.continuousOn.mul ((regular_cont c hm hd hD hr).sub
      continuousOn_const)).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [eventually_ge_atTop 0] with R hr
    refine ae_of_all _ (fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (bound c hm (hD x (Ioc_subset_Icc_self hx)) hr) (abs_nonneg _)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hw.abs.continuousOn.mul (continuousOn_const.mul
      ((hd.continuousOn.log (fun x hx => (hm.trans_le (hD x hx)).ne')).sub continuousOn_const))
  · refine ae_of_all _ (fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    exact (pointwise c hm (hD x (Ioc_subset_Icc_self hx))).const_mul _


theorem subtract_zero (c : Bool) (e : ℝ) (hm : 0 < M) (hd : Continuous D) (hw : Continuous w)
    (hD : ∀ x ∈ Icc (0:ℝ) 1, M ≤ D x) :
    Tendsto (fun R => loopFactor e * (∫ x in (0:ℝ)..1, w x * regulator c (D x) R) -
      loopFactor e * (∫ x in (0:ℝ)..1, w x * regulator c M R)) atTop
      (𝓝 (loopFactor e * ∫ x in (0:ℝ)..1, w x * (log M - log (D x)))) := by
  refine ((removal c hm hd hw hD).const_mul (loopFactor e)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hr
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (f := fun x => w x * regulator c (D x) R)
    (g := fun x => w x * regulator c M R)
    (hw.continuousOn.mul (regular_cont c hm hd hD hr)).intervalIntegrable
    (hw.continuousOn.mul continuousOn_const).intervalIntegrable,mul_sub]


end
end FromAxioms.QEDLoop
