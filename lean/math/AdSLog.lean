import math.AdSSource

/-!
# Coincident roots

For the two exact indicial terms at the BF bound we use the coefficient
of −log z as source. The additional inverse-log counterterm cancels the
divergence. Rescaling mixes the regular coefficient with the source.
-/
namespace Theory.AdSFlux
open Set Filter
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def doubleRoot (a : ℝ) (J V : E) (z : ℝ) := z^a • (V - Real.log z • J)

def logCutoff (a : ℝ) (φ : ℝ → E) (z : ℝ) :=
  -(1/2) * z^(-(2*a)) * ⟪φ z,momentum a φ z - (Real.log z)⁻¹ • φ z⟫_ℝ

theorem log_momentum (a : ℝ) (J V : E) {z : ℝ} (hz : 0 < z) :
    momentum a (doubleRoot a J V) z = -(z^a) • J := by
  have ha := Real.hasDerivAt_rpow_const (x := z) (p := a) (.inl hz.ne')
  have hb := ((Real.hasDerivAt_log hz.ne').smul_const J).const_sub V
  unfold momentum doubleRoot
  rw [(ha.fun_smul hb).deriv]
  rw [smul_add,smul_neg,smul_smul,smul_smul,smul_smul,
    Real.rpow_sub_one hz.ne', show z * (a * (z^a / z)) = a * z^a by field_simp]
  rw [smul_neg,smul_smul,show z * (z^a * z⁻¹) = z^a by field_simp]
  module

theorem log_limit (a : ℝ) (J V : E) :
    Tendsto (fun z => (-(Real.log z))⁻¹ • (z^(-a) • doubleRoot a J V z))
      (𝓝[>] 0) (𝓝 J) ∧
    Tendsto (logCutoff a (doubleRoot a J V)) (𝓝[>] 0) (𝓝 (-(1/2) * ⟪J,V⟫_ℝ)) := by
  have hv : Tendsto (fun z => J - (Real.log z)⁻¹ • V) (𝓝[>] 0) (𝓝 J) := by
    simpa using (tendsto_const_nhds (x := J) |>.sub
      (Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot.smul_const V))
  have hz : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧ Real.log z ≠ 0 :=
    Filter.Eventually.and self_mem_nhdsWithin ((Real.tendsto_log_nhdsGT_zero.eventually
      (eventually_lt_atBot 0)).mono fun _ h => h.ne)
  have aux (z : ℝ) (h : Real.log z ≠ 0) :
      (-(Real.log z))⁻¹ • (V - Real.log z • J) = J - (Real.log z)⁻¹ • V := by
    rw [inv_neg,neg_smul,smul_sub,inv_smul_smul₀ h,neg_sub]
  constructor
  · apply hv.congr'
    filter_upwards [hz] with z h
    rw [doubleRoot,smul_smul (z^(-a)),← Real.rpow_add h.1,neg_add_cancel,
      Real.rpow_zero,one_smul,aux z h.2]
  · have ht := (hv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := V))).const_mul (-(1/2))
    apply ht.congr'
    filter_upwards [hz] with z h
    rw [logCutoff,log_momentum a J V h.1,doubleRoot,smul_comm (Real.log z)⁻¹ (z^a),
      neg_smul,← smul_neg,← smul_sub,smul_sub (Real.log z)⁻¹,inv_smul_smul₀ h.2,
      show -J - ((Real.log z)⁻¹ • V - J) = (-(Real.log z))⁻¹ • V by
        rw [inv_neg,neg_smul]; abel,
      ← aux z h.2,Real.rpow_neg h.1.le,show 2*a = a+a by ring,Real.rpow_add h.1]
    simp only [real_inner_smul_left,real_inner_smul_right]
    have hn := (Real.rpow_pos_of_pos h.1 a).ne'
    field_simp

theorem log_dilation {r z : ℝ} (hr : 0 < r) (hz : 0 < z) (a : ℝ) (J V : E) :
    doubleRoot a J V (z/r) =
      doubleRoot a (r^(-a) • J) (r^(-a) • (V + Real.log r • J)) z := by
  unfold doubleRoot
  rw [Real.div_rpow hz.le hr.le,Real.log_div hz.ne' hr.ne',Real.rpow_neg hr.le,div_eq_mul_inv]
  module

theorem log_source (a : ℝ) {R : E →ₗ[ℝ] E} (hR : R.IsSymmetric) {W : E → ℝ}
    (hW : ∀ J, Tendsto (logCutoff a (doubleRoot a J (R J))) (𝓝[>] 0) (𝓝 (-W J))) (J K : E) :
    HasDerivAt (fun t : ℝ => W (J + t • K)) ⟪K,R J⟫_ℝ 0 := by
  have he : W = gaussian 1 R := by
    funext A
    have h := tendsto_nhds_unique (hW A) (log_limit a A (R A)).2
    rw [neg_mul,neg_inj] at h
    exact h
  rw [he]
  simpa only [one_mul] using variation 1 hR J K

end
end Theory.AdSFlux
