import math.AdSGlobal

/-!
# A reflecting but unstable extension

Take d = 3, ℓ = 0 and μ = −2. The variable u = tan ρ f obeys the
one-dimensional wave equation on a finite interval. Real Robin data have
zero skew boundary flux. A suitable Robin parameter gives eigenvalue −1.
-/
namespace Theory.AdSNormal.Robin
open Set Real MeasureTheory Filter
open scoped Topology
noncomputable section

def profile (u : ℝ → ℝ) (r : ℝ) := (cos r / sin r) * u r

def Boundary (β : ℝ) (u : ℝ → ℝ) :=
  u 0 = 0 ∧ deriv u (π/2) = β * u (π/2)

def wronskian (u v : ℝ → ℝ) (r : ℝ) := u r * deriv v r - deriv u r * v r

theorem reflecting {β : ℝ} {u v : ℝ → ℝ} (hu : Boundary β u) (hv : Boundary β v) :
    wronskian u v 0 = 0 ∧ wronskian u v (π/2) = 0 := by
  unfold wronskian
  rw [hu.1,hv.1,hu.2,hv.2]
  constructor <;> ring

variable {r : ℝ}

theorem cot_deriv (hr : r ∈ Ioo 0 (π/2)) :
    HasDerivAt (fun s => cos s / sin s) (-1/sin r ^ 2) r := by
  have hs := (interior hr).1.ne'
  apply ((hasDerivAt_cos r).fun_div (hasDerivAt_sin r) hs).congr_deriv
  congr 1
  nlinarith [sin_sq_add_cos_sq r]

theorem cot_deriv₂ (hr : r ∈ Ioo 0 (π/2)) :
    HasDerivAt (fun s => -1 / sin s ^ 2) (2*cos r / sin r ^ 3) r := by
  have hs := (interior hr).1.ne'
  apply ((hasDerivAt_const r (-1:ℝ)).fun_div
    ((hasDerivAt_sin r).pow 2) (pow_ne_zero _ hs)).congr_deriv
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  ring

theorem unitary (u : ℝ → ℝ) (hr : r ∈ Ioo 0 (π/2)) :
    tan r ^ 2 * profile u r ^ 2 = u r ^ 2 := by
  obtain ⟨hs,hc⟩ := interior hr
  rw [tan_eq_sin_div_cos,profile]
  field_simp

theorem reduced_flux {u v : ℝ → ℝ} (hu : DifferentiableAt ℝ u r)
    (hv : DifferentiableAt ℝ v r) (hr : r ∈ Ioo 0 (π/2)) :
    tan r ^ 2 * wronskian (profile u) (profile v) r = wronskian u v r := by
  obtain ⟨hs,hc⟩ := interior hr
  unfold wronskian profile
  rw [((cot_deriv hr).fun_mul hu.hasDerivAt).deriv,
    ((cot_deriv hr).fun_mul hv.hasDerivAt).deriv, tan_eq_sin_div_cos]
  field_simp
  ring

theorem reduced {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hr : r ∈ Ioo 0 (π/2)) :
    optical 3 0 (-2) (profile u) r = -profile (deriv (deriv u)) r := by
  have hd := hu.differentiable (by norm_num)
  have hd' := (hu.deriv' (n := 1)).differentiable one_ne_zero
  have e : deriv (profile u) =ᶠ[𝓝 r] (fun s =>
      (-1 / sin s ^ 2) * u s + (cos s / sin s) * deriv u s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact ((cot_deriv hs).fun_mul (hd s).hasDerivAt).deriv
  have h₂ := ((cot_deriv₂ hr).fun_mul (hd r).hasDerivAt).fun_add
    ((cot_deriv hr).fun_mul (hd' r).hasDerivAt)
  unfold optical
  rw [e.deriv_eq,h₂.deriv,e.eq_of_nhds]
  obtain ⟨hs,hc⟩ := interior hr
  unfold profile
  field_simp
  linear_combination -2 * u r * sin_sq_add_cos_sq r

def coupling : ℝ := cosh (π/2) / sinh (π/2)

theorem mixed : Boundary coupling sinh := by
  have hs : 0 < sinh (π/2) := sinh_pos_iff.mpr (by positivity)
  refine ⟨sinh_zero, ?_⟩
  rw [(hasDerivAt_sinh _).deriv, coupling, div_mul_cancel₀ _ hs.ne']

theorem center : Tendsto (profile sinh) (𝓝[>] 0) (𝓝 1) := by
  have hs : Tendsto (fun r : ℝ => r⁻¹ * sin r) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (hasDerivAt_sin 0).tendsto_slope_zero
  have ht : Tendsto (fun r : ℝ => r⁻¹ * sinh r) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (hasDerivAt_sinh 0).tendsto_slope_zero
  have hc : Tendsto cos (𝓝[≠] 0) (𝓝 1) := by
    simpa using continuous_cos.continuousAt (x := 0) |>.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  have h := hc.mul (ht.div hs one_ne_zero)
  rw [div_one,mul_one] at h
  apply (h.mono_left (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hn := (show 0 < r from hr).ne'
  unfold profile
  simp only [Pi.div_apply, mul_div_mul_left _ _ (inv_ne_zero hn)]
  ring

theorem finite_norm :
    IntegrableOn (fun r => tan r ^ 2 * profile sinh r ^ 2) (Ioo 0 (π/2)) := by
  refine ((continuous_sinh.pow 2).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self).congr_fun (fun r hr => ?_) measurableSet_Ioo
  exact (unitary _ hr).symm

theorem negative_mode (hr : r ∈ Ioo 0 (π/2)) :
    optical 3 0 (-2) (profile sinh) r = -profile sinh r := by
  rw [reduced (by fun_prop) hr]
  simp [Real.deriv_sinh,Real.deriv_cosh]

def growing (r t : ℝ) := exp t * profile sinh r

theorem unstable (hr : r ∈ Ioo 0 (π/2)) :
    -(3:ℝ)^2 / 4 < -2 ∧
    (∀ t, deriv (deriv (growing r)) t + exp t * optical 3 0 (-2) (profile sinh) r = 0) ∧
    Tendsto (growing r) atTop atTop := by
  obtain ⟨hs,hc⟩ := interior hr
  have hp := sinh_pos_iff.mpr hr.1
  refine ⟨by norm_num, fun t => ?_, tendsto_exp_atTop.atTop_mul_const
    (show 0 < profile sinh r by unfold profile; positivity)⟩
  have hd : deriv (growing r) = growing r :=
    funext fun u => ((hasDerivAt_exp u).mul_const (profile sinh r)).deriv
  rw [hd,hd,negative_mode hr,growing]
  ring

end
end Theory.AdSNormal.Robin
