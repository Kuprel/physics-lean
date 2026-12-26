import math.EuclideanDecay
import math.OperatorResolvent

/-!
# A spectral gap from Euclidean decay on a dense family

We use the full graph of a possibly unbounded self-adjoint Hamiltonian.
The conclusion gives a bounded inverse for H − λ on the entire Hilbert
space for every 0 < λ < Δ. This excludes continuous spectrum as well as
eigenvalues. The constants in the decay hypothesis need not be uniform.
-/
namespace Theory.EuclideanGap
open EuclideanDecay StoneCayley
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : E →ₗ.[ℂ] E} {Ω : E} {Δ r : ℝ} {D : Set E}

theorem gap (S : Heat H) (h : IsSelfAdjoint H) (unit : ‖Ω‖ = 1)
    (vac : (Ω,0) ∈ H.graph) (hd : denseAway Ω D) (hb : decays S D Δ)
    (hr : r ∈ Set.Ioo 0 Δ) : (r:ℂ) ∉ spectrum H := by
  have pos := hr.1
  have diff := sub_pos.mpr hr.2
  apply not_not.mpr
  apply invert h (k := (Δ-r)⁻¹ + r⁻¹) (by positivity)
  intro x y hp
  have adj := LinearPMap.adjoint_graph_eq_graph_adjoint h.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp h] at adj
  have orth : ⟪Ω,y⟫_ℂ = 0 := by
    have t := (Submodule.mem_adjoint_iff _ _).mp (adj ▸ hp : (x,y) ∈ H.graph.adjoint) Ω 0 vac
    simpa using t
  let a := ⟪Ω,x⟫_ℂ
  let u := x - a • Ω
  let z := y - (r:ℂ) • x
  have hΩ : ⟪Ω,u⟫_ℂ = 0 := by
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,unit]
    simp [a]
  have hΩ' : ⟪u,Ω⟫_ℂ = 0 := inner_eq_zero_symm.mp hΩ
  have hu : (u,y) ∈ H.graph := by
    simpa [u] using H.graph.sub_mem hp (H.graph.smul_mem a vac)
  have vz : ‖a • Ω‖ ≤ r⁻¹ * ‖z‖ := by
    have b := norm_inner_le_norm (𝕜 := ℂ) Ω z
    rw [show ⟪Ω,z⟫_ℂ = -(r:ℂ)*a by
      rw [inner_sub_right,inner_smul_right,orth,zero_sub,neg_mul],norm_mul,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos pos,unit,one_mul] at b
    rw [norm_smul,unit,mul_one,le_inv_mul_iff₀ pos]
    exact b
  have ux : ⟪u,x⟫_ℂ = ⟪u,u⟫_ℂ := by
    conv_lhs => rhs; rw [show x = u + a • Ω by simp [u]]
    rw [inner_add_right,inner_smul_right,hΩ',mul_zero,add_zero]
  have uz : (Δ-r) * ‖u‖^2 ≤ ‖u‖ * ‖z‖ := by
    have b := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u z)
    have eq : (⟪u,z⟫_ℂ).re = (⟪u,y⟫_ℂ).re - r*‖u‖^2 := by
      rw [inner_sub_right,inner_smul_right,ux,inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    rw [eq] at b
    linarith [form_bound S hd hb hu hΩ]
  have le : ‖u‖ ≤ (Δ-r)⁻¹ * ‖z‖ := by
    rw [le_inv_mul_iff₀ diff]
    rcases (norm_nonneg u).eq_or_lt with e|e
    · rw [← e,mul_zero]; exact norm_nonneg _
    · apply le_of_mul_le_mul_left _ e
      linarith
  rw [add_mul]
  exact (norm_le_norm_sub_add x (a • Ω)).trans (add_le_add le vz)

end
end Theory.EuclideanGap
