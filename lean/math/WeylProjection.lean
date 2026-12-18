import math.WeylGaussian

/-!
# A nonzero Gaussian projection in a regular Weyl representation

Conjugation by Weyl operators takes the Gaussian average to every Fourier
coefficient of the weighted orbit. Fourier inversion then proves nonvanishing.
-/
namespace Theory.Weyl
open MeasureTheory Complex FourierTransform
open scoped InnerProductSpace Real ComplexConjugate
noncomputable section

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure System (F : Frame V) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  W : V → H ≃ₗᵢ[ℂ] H
  zero : ∀ v, W 0 v = v
  mul : ∀ a b v, W a (W b v) = phase F a b • W (a+b) v

namespace System

variable {F : Frame V} (S : System F H)

def Regular := ∀ v, Continuous (fun z => S.W z v)

theorem move (a : V) (v w : H) :
    ⟪S.W a v,w⟫_ℂ = ⟪v,S.W (-a) w⟫_ℂ := by
  rw [← (S.W (-a)).inner_map_map (S.W a v) w,S.mul,phase_inv,neg_add_cancel,S.zero,one_smul]

theorem conjugation (a z : V) (v : H) :
    S.W (-a) (S.W z (S.W a v)) =
      exp (↑(-2 * π * ⟪z,F.J a⟫_ℝ) * I) • S.W z v := by
  rw [S.mul z a,map_smul,S.mul,smul_smul,show -a+(z+a) = z by abel]
  congr 1
  simp only [phase,map_neg,inner_neg_left,inner_add_right,diag,
    F.skew z a,real_inner_comm z (F.J a),← exp_add,ofReal_mul,ofReal_neg,ofReal_ofNat]
  congr 1
  push_cast
  ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def projection (v : H) : H := ∫ z, gaussian z • S.W z v

theorem projection_smul (c : ℂ) (v : H) : S.projection (c • v) = c • S.projection v := by
  unfold projection
  simp_rw [map_smul,smul_comm (gaussian _) c,integral_smul]

theorem integrable_orbit (h : S.Regular) (v : H) :
    Integrable (fun z => gaussian z • S.W z v) := by
  apply (integrable_norm_iff ((continuous_gaussian.smul (h v)).aestronglyMeasurable)).mp
  change Integrable (fun z => ‖gaussian z • S.W z v‖)
  simp only [norm_smul,LinearIsometryEquiv.norm_map]
  exact gaussian_integrable.norm.mul_const _

variable [CompleteSpace H]

theorem symmetric (h : S.Regular) (u v : H) :
    ⟪S.projection u,v⟫_ℂ = ⟪u,S.projection v⟫_ℂ := by
  unfold projection
  rw [← inner_conj_symm,← integral_inner (S.integrable_orbit h u),← integral_conj,
    ← integral_inner (S.integrable_orbit h v),
    ← integral_neg_eq_self (fun z => ⟪u,gaussian z • S.W z v⟫_ℂ) volume]
  simp_rw [inner_conj_symm,inner_smul_left,gaussian_real,gaussian_neg,inner_smul_right,S.move]

private theorem map_integral (a : V) (f : V → H) :
    S.W a (∫ z, f z) = ∫ z, S.W a (f z) :=
  ((S.W a).toLinearIsometry.integral_comp_comm f).symm

theorem conjugate_projection (a : V) (v : H) :
    S.W (-a) (S.projection (S.W a v)) =
      𝓕 (fun z => gaussian z • S.W z v) (F.J a) := by
  rw [projection,S.map_integral,Real.fourier_eq']
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [map_smul,S.conjugation,smul_comm])

theorem nonzero (h : S.Regular) [Nontrivial H] : ∃ v, S.projection v ≠ 0 := by
  by_contra! he
  obtain ⟨v,hv⟩ := exists_ne (0 : H)
  let f (z : V) := gaussian z • S.W z v
  have hf : 𝓕 f = 0 := by
    funext w
    obtain ⟨a,rfl⟩ := F.J.surjective w
    change 𝓕 (fun z => gaussian z • S.W z v) (F.J a) = 0
    rw [← S.conjugate_projection,he,map_zero]
  have e := (continuous_gaussian.smul (h v)).fourierInv_fourier_eq
    (S.integrable_orbit h v) (show Integrable (𝓕 f) by rw [hf]; exact integrable_zero _ _ _)
  change 𝓕⁻ (𝓕 f) = f at e
  rw [hf,show 𝓕⁻ (0 : V → H) = 0 by ext; simp [Real.fourierInv_eq]] at e
  exact hv (by simpa [f,S.zero] using (congrFun e 0).symm)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace H] in
private theorem kernel_norm (a b z : V) (v : H) :
    ‖kernel F a b z • S.W b v‖ = ‖gaussian z‖ * ‖gaussian (b-(z+a))‖ * ‖v‖ := by
  simp [kernel,norm_smul]

omit [CompleteSpace H] in
private theorem fubini (h : S.Regular) (a : V) (v : H) :
    Integrable (Function.uncurry (fun z b => kernel F a b z • S.W b v))
      (volume.prod volume) := by
  have hc : Continuous (Function.uncurry (fun z b => kernel F a b z • S.W b v)) := by
    have hv := h v
    unfold Function.uncurry kernel gaussian phase
    fun_prop
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  simp only [Function.uncurry_apply_pair,S.kernel_norm]
  constructor
  · refine Filter.Eventually.of_forall fun z => ?_
    apply (integrable_norm_iff (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mp
    change Integrable (fun y => ‖kernel F a y z • S.W y v‖)
    simp_rw [S.kernel_norm]
    exact (((gaussian_integrable.norm.comp_sub_right (z+a)).const_mul _).mul_const _)
  · simp_rw [integral_mul_const, integral_const_mul,
      integral_sub_right_eq_self (fun z => ‖gaussian z‖)]
    exact (gaussian_integrable.norm.mul_const _).mul_const _

/-- The scalar compression identity, also giving idempotence at zero. -/
theorem compression (h : S.Regular) (a : V) (v : H) :
    S.projection (S.W a (S.projection v)) = gaussian a • S.projection v := by
  calc
    _ = ∫ z, ∫ b, kernel F a b z • S.W b v := by
      unfold projection
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [S.map_integral,S.map_integral,← integral_smul,
        ← integral_add_left_eq_self (fun b => kernel F a b z • S.W b v) (z+a)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [map_smul,map_smul,S.mul,S.mul,kernel,add_sub_cancel_left]
      simp only [smul_smul]
      congr 1
      ring
    _ = ∫ b, ∫ z, kernel F a b z • S.W b v := integral_integral_swap (S.fubini h a v)
    _ = _ := by
      simp_rw [integral_smul_const,kernel_integral,mul_smul,integral_smul,projection]

theorem idempotent (h : S.Regular) (v : H) : S.projection (S.projection v) = S.projection v := by
  simpa [S.zero] using S.compression h 0 v

theorem gaussian_vector (h : S.Regular) [Nontrivial H] :
    ∃ Ω : H, ‖Ω‖ = 1 ∧ ∀ a, ⟪Ω,S.W a Ω⟫_ℂ = gaussian a := by
  obtain ⟨v,hv⟩ := S.nonzero h
  let Ω := (‖S.projection v‖⁻¹ : ℂ) • S.projection v
  have unit : ‖Ω‖ = 1 := by
    simp [Ω,norm_smul,norm_ne_zero_iff.mpr hv]
  have fix : S.projection Ω = Ω := by
    unfold Ω
    rw [S.projection_smul,S.idempotent h]
  refine ⟨Ω,unit,fun a => ?_⟩
  calc
    _ = ⟪Ω,S.projection (S.W a Ω)⟫_ℂ := by rw [← S.symmetric h,fix]
    _ = gaussian a := by
      have e := S.compression h a Ω
      rw [fix] at e
      rw [e,inner_smul_right,inner_self_eq_norm_sq_to_K,unit]
      simp

end System
end
end Theory.Weyl
