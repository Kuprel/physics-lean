import math.WilsonShell

/-!
# Integrating an oscillation against a compactly supported derivative

A smooth cutoff is locally constant at every possible singularity.
This makes the weighted integrand continuous even when the original
function has no bound as it approaches those points.
-/

set_option autoImplicit false

namespace Theory.WilsonFlux
noncomputable section
open WilsonShell WilsonAxes MeasureTheory Set Filter Topology Function
open scoped ContDiff

abbrev Cutoff := Point → ℝ

structure Smooth (φ : Cutoff) : Prop where
  regular : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ

def value (v : Point) (φ : Cutoff) (x : Point) := fderiv ℝ φ x v

def cost (v : Point) (φ : Cutoff) : ℝ := ∫ x, |value v φ x|

def weight (v : Point) (φ : Cutoff) (F : Point → ℂ) (x : Point) :=
  (value v φ x : ℂ) * F x

def form (v : Point) (φ : Cutoff) (F : Point → ℂ) : ℂ := ∫ x, weight v φ F x

variable {φ ψ : Cutoff} {x : Point} {a : ℝ}

theorem locally_zero (h : φ =ᶠ[𝓝 x] (fun _ => a)) (v : Point) :
    value v φ =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [h.fderiv (𝕜:=ℝ)] with y hy
  simp [value,hy]

theorem constant_zero (h : φ =ᶠ[𝓝 x] (fun _ => a)) (v : Point) :
    value v φ x = 0 := (locally_zero h v).eq_of_nhds

namespace Smooth

variable (h : Smooth φ)
include h

theorem deriv (v : Point) : Continuous (value v φ) :=
  (h.regular.continuous_fderiv (by simp)).clm_apply continuous_const

theorem support (v : Point) : HasCompactSupport (value v φ) :=
  (h.compact.fderiv ℝ).comp_left (g:=fun A : Point →L[ℝ] ℝ => A v) rfl

theorem integrable (v : Point) : Integrable (value v φ) :=
  (h.deriv v).integrable_of_hasCompactSupport (h.support v)

theorem vanishes (v : Point) : (∫ x, value v φ x) = 0 := by
  have k := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=volume) (v:=v) (f:=fun _ => (1:ℝ)) (g:=φ)
    (by simp) (by simp only [one_mul]; exact h.integrable v)
    (by simpa only [one_mul] using h.regular.continuous.integrable_of_hasCompactSupport h.compact)
    (fun _ _ => differentiableAt_const _) (fun _ _ => h.regular.differentiable (by simp) _)
  simpa [value] using k

theorem sub (g : Smooth ψ) : Smooth (φ-ψ) :=
  ⟨h.regular.sub g.regular,h.compact.sub g.compact⟩

end Smooth


variable {I : Type*} {p : I → Point} {F : Point → ℂ}

def Regular (p : I → Point) (F : Point → ℂ) : Prop :=
  ∀ x ∉ range p, ContinuousAt F x

structure Flat (p : I → Point) (φ : Cutoff) : Prop extends Smooth φ where
  fixed : ∀ i, ∃ c : ℝ, φ =ᶠ[𝓝 (p i)] fun _ => c

namespace Flat

variable (h : Flat p φ)
include h

theorem vanish (v : Point) (i : I) : value v φ (p i) = 0 := by
  obtain ⟨c,a⟩ := h.fixed i
  exact constant_zero a v

theorem continuous_weight (d : Regular p F) (v : Point) :
    Continuous (weight v φ F) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases u : x ∈ range p
  · obtain ⟨i,rfl⟩ := u
    obtain ⟨c,k⟩ := h.fixed i
    apply (continuousAt_const (y:=(0:ℂ))).congr
    filter_upwards [locally_zero k v] with x hx
    simp [weight,hx]
  exact (h.toSmooth.deriv v).continuousAt.ofReal.mul (d x u)

theorem integrable_weight (d : Regular p F) (v : Point) :
    Integrable (weight v φ F) := by
  apply (h.continuous_weight d v).integrable_of_hasCompactSupport
  apply (h.toSmooth.support v).mono
  intro x
  exact fun a b => a (by simp [weight,show value v φ x = 0 from b])

theorem form_sub (k : Flat p ψ) (d : Regular p F) (v : Point) :
    form v (φ-ψ) F = form v φ F - form v ψ F := by
  rw [form,form,form,← integral_sub (h.integrable_weight d v) (k.integrable_weight d v)]
  apply integral_congr_ae
  filter_upwards with x
  rw [weight,value,fderiv_sub (h.regular.differentiable (by simp) x)
    (k.regular.differentiable (by simp) x)]
  simp [weight,value,sub_mul]

end Flat


theorem form_bound (h : Flat p φ) (d : Regular p F) (v : Point) {B b : ℝ}
    (u : ∀ x, value v φ x ≠ 0 → |(F x).re - b| ≤ B) :
    |(form v φ F).re| ≤ cost v φ * B := by
  have j := h.integrable_weight d v
  have k := j.re
  have e : (form v φ F).re = ∫ x, value v φ x * (F x).re := by
    rw [form,← RCLike.re_eq_complex_re,← integral_re j]
    simp only [weight,RCLike.re_eq_complex_re,Complex.re_ofReal_mul]
  simp only [weight,RCLike.re_eq_complex_re,Complex.re_ofReal_mul] at k
  have i := h.toSmooth.integrable v
  have y : (form v φ F).re = ∫ x, value v φ x * ((F x).re - b) := by
    simp only [e,mul_sub,integral_sub k (i.mul_const b),integral_mul_const,h.toSmooth.vanishes,
      zero_mul,sub_zero]
  rw [y,cost,← integral_mul_const,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (i.abs.mul_const B)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul]
  by_cases a : value v φ x = 0
  · simp [a]
  exact mul_le_mul_of_nonneg_left (u x a) (abs_nonneg _)

def bump : ContDiffBump (0 : Point) := ⟨1/16,1/8,by norm_num,by norm_num⟩

def cutoff (L : ℝ) : Cutoff := fun x => bump (L⁻¹ • x)

variable {L : ℝ}

theorem inside (h : 0 < L) (a : ‖x‖ < L/16) : cutoff L =ᶠ[𝓝 x] (fun _ => 1) := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds a)] with y hy
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ h]
  change ‖y‖ ≤ L * (1/16)
  linarith

theorem outside (h : 0 < L) (a : L/8 < ‖x‖) : cutoff L =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds a)] with y hy
  apply bump.zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ h]
  change L * (1/8) ≤ ‖y‖
  linarith

theorem band (h : 0 < L) {v : Point} (e : value v (cutoff L) x ≠ 0) :
    L/16 ≤ ‖x‖ ∧ ‖x‖ ≤ L/8 :=
  ⟨le_of_not_gt fun b => e (constant_zero (inside h b) _),
    le_of_not_gt fun b => e (constant_zero (outside h b) _)⟩

theorem smooth_cutoff (h : 0 < L) : Smooth (cutoff L) := by
  refine ⟨bump.contDiff.comp (f:=fun x : Point => L⁻¹ • x) (by fun_prop),?_⟩
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Point) (L/8))
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  exact (outside h hx).eq_of_nhds


theorem dilate_value (L : ℝ) (x v : Point) :
    value v (cutoff L) x = L⁻¹ * value v bump (L⁻¹ • x) := by
  let S : Point →L[ℝ] Point := L⁻¹ • ContinuousLinearMap.id ℝ Point
  change fderiv ℝ (bump ∘ S) x v = _
  rw [fderiv_comp x ((bump.contDiff (n:=1)).differentiable (by simp) _) S.differentiableAt,
    S.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply]
  exact map_smul (fderiv ℝ (⇑bump) (S x)) L⁻¹ v

/-- In four dimensions the volume factor is canceled in one
direction by the derivative on the cutoff. -/
theorem surface_cost (h : 0 < L) (v : Point) : cost v (cutoff L) = L^3 * cost v bump := by
  simp only [cost,dilate_value,abs_mul,abs_of_pos (inv_pos.mpr h),integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun y => |value v bump y|) h.le]
  have r : Module.finrank ℝ Point = 4 := by simp [Point,Vec]
  rw [r,smul_eq_mul]
  field_simp

theorem cost_nonneg (v : Point) (φ : Cutoff) : 0 ≤ cost v φ :=
  integral_nonneg (fun _ => abs_nonneg _)


end
end Theory.WilsonFlux
