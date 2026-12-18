import math.AdSScalar

/-!
# The renormalized free scalar flux

After subtraction of local terms consider a boundary profile
z^α J + z^Δ v(z) in a real inner product space. We allow both v and
its rescaled derivative to have remainders. The outward normal at
the cutoff points toward decreasing z. We set the action normalization
and the radius prefactor to one.
-/
namespace Theory.AdSFlux
open Set Filter
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α Δ z : ℝ} {v : ℝ → E} {V : E}

def field (α Δ : ℝ) (J : E) (v : ℝ → E) (z : ℝ) :=
  z^α • J + z^Δ • v z

def momentum (α : ℝ) (φ : ℝ → E) (z : ℝ) :=
  z • deriv φ z - α • φ z

def cutoff (d α : ℝ) (φ : ℝ → E) (z : ℝ) :=
  -(1/2) * z^(-d) * ⟪φ z,momentum α φ z⟫_ℝ

theorem leading (h : α < Δ) (J : E) (hv : Tendsto v (𝓝[>] 0) (𝓝 V)) :
    Tendsto (fun z => z^(-α) • field α Δ J v z) (𝓝[>] 0) (𝓝 J) := by
  have hp := sub_pos.mpr h
  have hz : Tendsto (fun z : ℝ => z^(Δ-α)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (Real.continuous_rpow_const hp.le).continuousAt.tendsto (a := 0))
  have ht := (hz.smul hv).const_add J
  rw [zero_smul,add_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz'
  have hz₀ : 0 < z := hz'
  rw [field,smul_add,smul_smul,smul_smul,← Real.rpow_add hz₀,← Real.rpow_add hz₀,
    neg_add_cancel,Real.rpow_zero,one_smul,sub_eq_neg_add]

theorem momentum_eq (α Δ : ℝ) (J : E) (hz : 0 < z) (hv : DifferentiableAt ℝ v z) :
    momentum α (field α Δ J v) z = z^Δ • ((Δ-α) • v z + z • deriv v z) := by
  have ha := (Real.hasDerivAt_rpow_const (x := z) (p := α) (.inl hz.ne')).smul_const J
  have hb := (Real.hasDerivAt_rpow_const (x := z) (p := Δ) (.inl hz.ne')).fun_smul hv.hasDerivAt
  unfold momentum field
  rw [(ha.fun_add hb).deriv]
  have h (p : ℝ) : z * (p * z^(p-1)) = z^p * p := by
    rw [Real.rpow_sub_one hz.ne']
    field_simp
  simp only [smul_add,smul_smul,h]
  module

theorem response (α Δ : ℝ) (J : E) (hv : Tendsto v (𝓝[>] 0) (𝓝 V))
    (hd : ∀ᶠ z in 𝓝[>] 0, DifferentiableAt ℝ v z)
    (hr : Tendsto (fun z => z • deriv v z) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun z => z^(-Δ) • momentum α (field α Δ J v) z)
      (𝓝[>] 0) (𝓝 ((Δ-α) • V)) := by
  have ht := (hv.const_smul (Δ-α)).add hr
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,hd] with z hz hd'
  have hz' : 0 < z := hz
  rw [momentum_eq α Δ J hz' hd',smul_smul,← Real.rpow_add hz',neg_add_cancel,
    Real.rpow_zero,one_smul]

theorem on_shell {d : ℝ} (h : d-Δ < Δ) (J : E) (hv : Tendsto v (𝓝[>] 0) (𝓝 V))
    (hd : ∀ᶠ z in 𝓝[>] 0, DifferentiableAt ℝ v z)
    (hr : Tendsto (fun z => z • deriv v z) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (cutoff d (d-Δ) (field (d-Δ) Δ J v)) (𝓝[>] 0)
      (𝓝 (-((2*Δ-d)/2) * ⟪J,V⟫_ℝ)) := by
  have ht := ((leading h J hv).inner (𝕜 := ℝ) (response (d-Δ) Δ J hv hd hr)).const_mul (-(1/2))
  rw [real_inner_smul_right,show -(1/2:ℝ) * ((Δ-(d-Δ)) * ⟪J,V⟫_ℝ) =
    -((2*Δ-d)/2) * ⟪J,V⟫_ℝ by ring] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz₀ : 0 < z := hz
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc (z^(-(d-Δ))),
    ← Real.rpow_add hz₀,show -(d-Δ)+ -Δ = -d by ring,cutoff,mul_assoc]

end
end Theory.AdSFlux
