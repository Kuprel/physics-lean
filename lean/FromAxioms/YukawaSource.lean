import FromAxioms.YukawaLayers

/-!
# Yukawa Green function in three dimensions

With inverse range m ≥ 0 the operator is −Δ + m². The value assigned at
the origin is immaterial under integration. Testing against every Schwartz
function retains the point source. The massless limit holds under this
pairing as well as at every nonzero displacement.
-/
namespace FromAxioms.YukawaSource
noncomputable section
open Set MeasureTheory Real FourierTransform QEDCoulomb
open scoped SchwartzMap

open Filter Topology Bornology Laplacian

def radial (m r : ℝ) := (4*π)⁻¹ * (Real.exp (-(m*r)) * r⁻¹)
def kernel (m : ℝ) (x : Space) := radial m ‖x‖
def symbol (m : ℝ) (k : Space) := (2 * π)^2 * ‖k‖^2 + m^2

theorem fourier {m : ℝ} (hm : 0 ≤ m) (φ : 𝓢(Space, ℂ)) :
    (∫ x, kernel m x • φ x) = ∫ k, (symbol m k)⁻¹ • (𝓕 φ) k := by
  let a := m / (2 * π)
  have h (x) : kernel m x = (4*π)⁻¹ * YukawaLayers.tail a x := by
    rw [kernel, radial, YukawaLayers.tail, show 2 * π * a = m by unfold a; field_simp]
  have hk (k) : (symbol m k)⁻¹ = (4*π)⁻¹ * YukawaLayers.pole a k := by
    rw [YukawaLayers.pole, ← mul_inv]
    congr 1
    unfold symbol a
    field_simp
    ring
  simp only [h, hk, mul_smul, integral_smul, YukawaLayers.transform (show 0 ≤ a by
    unfold a; positivity)]

def operator (m : ℝ) (φ : 𝓢(Space, ℂ)) := -(Δ φ) + m^2 • φ

theorem multiplier (m : ℝ) (φ : 𝓢(Space, ℂ)) (k : Space) :
    (𝓕 (operator m φ)) k = symbol m k • (𝓕 φ) k := by
  rw [operator, FourierTransform.fourier_add, FourierTransform.fourier_smul]
  rw [add_apply, smul_apply, laplacian_symbol, symbol, add_smul]

/-- The distributional equation (−Δ + m²)G = δ₀, including m = 0. -/
theorem point_source {m : ℝ} (hm : 0 ≤ m) (φ : 𝓢(Space, ℂ)) :
    (∫ x, kernel m x • (operator m φ) x) = φ 0 := by
  have hi : (∫ k, (𝓕 φ) k) = φ 0 := by
    have h := congrArg (fun f : 𝓢(Space, ℂ) => f 0)
      (fourierInv_fourier_eq (F := 𝓢(Space, ℂ)) φ)
    change (𝓕⁻ (𝓕 φ)) 0 = _ at h
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h
    simpa using h
  rw [fourier hm, ← hi]
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ k : Space, k ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with k hk
  have hs : symbol m k ≠ 0 := by unfold symbol; positivity
  rw [multiplier, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- After removing exp(−m r), the amplitude still tends to zero. -/
theorem exponential (m : ℝ) :
    Tendsto (fun x : Space => Real.exp (m * ‖x‖) * kernel m x)
      (cobounded Space) (𝓝 0) := by
  have h (x : Space) : Real.exp (m * ‖x‖) * kernel m x = (4*π)⁻¹ * ‖x‖⁻¹ := by
    rw [kernel, radial, mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
  simp only [h]
  simpa using (tendsto_norm_cobounded_atTop (E := Space)).inv_tendsto_atTop.const_mul (4*π)⁻¹

theorem coulomb (x : Space) : kernel 0 x = potential 1 1 1 x := by
  simp [kernel, radial, potential]

theorem massless_limit (x : Space) :
    Tendsto (fun m : ℝ => kernel m x) (𝓝[>] 0) (𝓝 (potential 1 1 1 x)) := by
  rw [← coulomb]
  exact (show Continuous (fun m : ℝ => kernel m x) by unfold kernel radial; fun_prop).continuousWithinAt

theorem bound {m : ℝ} (hm : 0 ≤ m) (φ : 𝓢(Space, ℂ)) (x : Space) :
    ‖kernel m x • φ x‖ ≤ (4*π)⁻¹ * (‖x‖⁻¹ * ‖φ x‖) := by
  rw [norm_smul, kernel, radial, Real.norm_of_nonneg (by positivity), mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (by positivity)

theorem integrable {m : ℝ} (hm : 0 ≤ m) (φ : 𝓢(Space, ℂ)) :
    Integrable (fun x => kernel m x • φ x) := by
  have hi := (inverse_power_integrable φ 1 (by decide)).const_mul (4*π)⁻¹
  simp only [pow_one] at hi
  exact hi.mono' (by unfold kernel radial; fun_prop) (Filter.Eventually.of_forall (bound hm φ))

theorem distribution_limit (φ : 𝓢(Space, ℂ)) :
    Tendsto (fun m : ℝ => ∫ x, kernel m x • φ x) (𝓝[>] 0)
      (𝓝 (∫ x, potential 1 1 1 x • φ x)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (4*π)⁻¹ * (‖x‖⁻¹ * ‖φ x‖)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with m hm
    exact (integrable (le_of_lt hm) φ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with m hm
    exact Filter.Eventually.of_forall (bound (le_of_lt hm) φ)
  · simpa only [pow_one] using (inverse_power_integrable φ 1 (by decide)).const_mul (4*π)⁻¹
  · filter_upwards with x
    exact (massless_limit x).smul tendsto_const_nhds

theorem decay {m : ℝ} (hm : 0 < m) :
    (∀ᶠ x : Space in cobounded Space, ‖kernel m x‖ ≤ Real.exp (-(m * ‖x‖))) ∧
    Tendsto (kernel m) (cobounded Space) (𝓝 0) := by
  have he : ∀ᶠ x : Space in cobounded Space, ‖kernel m x‖ ≤ Real.exp (-(m * ‖x‖)) := by
    filter_upwards [(exponential m).eventually (gt_mem_nhds zero_lt_one)] with x hx
    change Real.exp (m * ‖x‖) * kernel m x < 1 at hx
    rw [Real.norm_of_nonneg (by unfold kernel radial; positivity), Real.exp_neg, ← one_div,
      le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hx.le
  refine ⟨he, squeeze_zero_norm' he ?_⟩
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((tendsto_norm_cobounded_atTop (E := Space)).const_mul_atTop hm))

end
end FromAxioms.YukawaSource
