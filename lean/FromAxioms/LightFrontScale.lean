import FromAxioms.LightFrontTensor

/-!
# Unitary dilation in one Fourier variable

The mass-shell parametrization uses angular momentum. Unitary dilation
accounts for the change from the Fourier convention with a factor of
two pi, including its square-root Jacobian.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

variable {c : ℝ}

theorem dilation_preserves (h : 0 < c) :
    Measure.QuasiMeasurePreserving (fun x : ℝ => c*x) volume volume :=
  Measure.quasiMeasurePreserving_smul volume h.ne'

theorem scale_mem (h : 0 < c) (x : Waves ℝ) :
    MemLp (fun t => (Real.sqrt c:ℂ) * x (c*t)) 2 volume := by
  have i : MemLp (fun t => x (c*t)) 2 volume := by
    exact (memLp_two_iff_integrable_sq_norm
      ((Lp.aestronglyMeasurable x).comp_quasiMeasurePreserving (dilation_preserves h))).mpr
      ((Lp.memLp x).norm.integrable_sq.comp_mul_left' h.ne')
  exact i.const_mul _

def scaleOp (h : 0 < c) (x : Waves ℝ) : Waves ℝ := (scale_mem h x).toLp _

theorem scale_ae (h : 0 < c) (x : Waves ℝ) :
    ⇑(scaleOp h x) =ᵐ[volume] fun t => (Real.sqrt c:ℂ) * x (c*t) :=
  (scale_mem h x).coeFn_toLp

theorem scale_inner (h : 0 < c) (x y : Waves ℝ) :
    ⟪scaleOp h x,scaleOp h y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = ∫ t, (c:ℂ) * ⟪x (c*t),y (c*t)⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [scale_ae h x,scale_ae h y] with t hx hy
      have hc : (Real.sqrt c:ℂ)^2 = c := by rw [← ofReal_pow,Real.sq_sqrt h.le]
      rw [hx,hy,RCLike.inner_apply,RCLike.inner_apply,map_mul,conj_ofReal]
      linear_combination (y (c*t) * conj (x (c*t))) * hc
    _ = _ := by
      rw [integral_const_mul,Measure.integral_comp_mul_left
        (fun z => ⟪x z,y z⟫_ℂ) c,abs_of_pos (inv_pos.mpr h),real_smul,← mul_assoc,
        ← ofReal_mul,mul_inv_cancel₀ h.ne',ofReal_one,one_mul]

def dilation (h : 0 < c) : Waves ℝ ≃ₗᵢ[ℂ] Waves ℝ := by
  let T : Waves ℝ →ₗᵢ[ℂ] Waves ℝ := {
    toFun := scaleOp h
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [scale_ae h (x+y),scale_ae h x,scale_ae h y,
        (dilation_preserves h).ae (Lp.coeFn_add x y),Lp.coeFn_add (scaleOp h x) (scaleOp h y)]
        with t a b d e f
      simp only [a,f,Pi.add_apply,e,b,d,mul_add]
    map_smul' := by
      intro z x
      apply Lp.ext
      filter_upwards [scale_ae h (z • x),scale_ae h x,(dilation_preserves h).ae
        (Lp.coeFn_smul z x),Lp.coeFn_smul z (scaleOp h x)] with t a b d e
      simp only [RingHom.id_apply,a,e,Pi.smul_apply,d,b,smul_eq_mul,mul_left_comm]
    norm_map' := by
      intro x
      change ‖scaleOp h x‖ = ‖x‖
      rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),scale_inner,← norm_eq_sqrt_re_inner] }
  apply LinearIsometryEquiv.ofSurjective T
  intro x
  refine ⟨scaleOp (inv_pos.mpr h) x,?_⟩
  apply Lp.ext
  filter_upwards [scale_ae h (scaleOp (inv_pos.mpr h) x),
    (dilation_preserves h).ae (scale_ae (inv_pos.mpr h) x)] with t a b
  change scaleOp h _ t = x t
  rw [a,b,inv_mul_cancel_left₀ h.ne',← mul_assoc,← ofReal_mul,← Real.sqrt_mul h.le,
    mul_inv_cancel₀ h.ne',Real.sqrt_one,ofReal_one,one_mul]

theorem dilation_ae (h : 0 < c) (x : Waves ℝ) :
    ⇑(dilation h x) =ᵐ[volume] fun t => (Real.sqrt c:ℂ) * x (c*t) :=
  scale_ae h x

end
end FromAxioms.LightFront
