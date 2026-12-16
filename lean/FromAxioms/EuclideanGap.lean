import FromAxioms.EuclideanDecay
import FromAxioms.StoneCayley

/-!
# A spectral gap from Euclidean decay on a dense family

We use the full graph of a possibly unbounded self-adjoint Hamiltonian.
The conclusion gives a bounded inverse for H − λ on the entire Hilbert
space for every 0 < λ < Δ. This excludes continuous spectrum as well as
eigenvalues. The constants in the decay hypothesis need not be uniform.
-/
namespace FromAxioms.EuclideanGap
open EuclideanDecay StoneCayley
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : E →ₗ.[ℂ] E} {Ω : E} {Δ r : ℝ} {D : Set E}

/-- A spectral parameter in the resolvent has a bounded, everywhere
defined inverse into the graph domain. -/
def Resolvent (H : E →ₗ.[ℂ] E) (z : ℂ) : Prop :=
  ∃ R : E →L[ℂ] H.graph,
    (∀ y, shift H (-z) (R y) = y) ∧ (∀ x, R (shift H (-z) x) = x)

def spectrum (H : E →ₗ.[ℂ] E) := {z | ¬ Resolvent H z}

private theorem onto (h : IsSelfAdjoint H)
    {K : NNReal} (lo : AntilipschitzWith K (shift H (-(r:ℂ)))) :
    Function.Surjective (shift H (-(r:ℂ))) := by
  have : IsClosed (H.graph : Set (E × E)) := h.isClosed
  have : CompleteSpace H.graph := IsClosed.completeSpace_coe
  let S := LinearMap.range (shift H (-(r:ℂ))).toLinearMap
  have : IsClosed (S : Set E) := lo.isClosed_range (shift H (-(r:ℂ))).uniformContinuous
  have : CompleteSpace S := IsClosed.completeSpace_coe
  have hs : Sᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have e := LinearPMap.adjoint_graph_eq_graph_adjoint h.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp h] at e
    have p : (x,(r:ℂ) • x) ∈ H.graph := by
      rw [e, Submodule.mem_adjoint_iff]
      intro a b hab
      have k := (Submodule.mem_orthogonal S x).mp hx _ ⟨⟨(a,b),hab⟩,rfl⟩
      change ⟪b + (-(r:ℂ)) • a,x⟫_ℂ = 0 at k
      rw [inner_smul_right]
      rw [inner_add_left,inner_smul_left,map_neg,Complex.conj_ofReal,neg_mul,
        ← sub_eq_add_neg] at k
      exact k
    have z : (⟨(x,(r:ℂ) • x),p⟩ : H.graph) = 0 := by
      apply lo.injective
      rw [map_zero]
      change (r:ℂ) • x + (-(r:ℂ)) • x = 0
      rw [neg_smul,add_neg_cancel]
    exact congrArg (fun p : H.graph => p.val.1) z
  exact LinearMap.range_eq_top.mp (Submodule.orthogonal_eq_bot_iff.mp hs)

theorem invert (h : IsSelfAdjoint H) {k : ℝ} (hk : 0 ≤ k)
    (lower : ∀ x y : E, (x,y) ∈ H.graph → ‖x‖ ≤ k * ‖y - (r:ℂ) • x‖) :
    Resolvent H r := by
  let c := max k (1 + |r| * k)
  have lo : AntilipschitzWith ⟨c,hk.trans (le_max_left _ _)⟩ (shift H (-(r:ℂ))) := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro p
    obtain ⟨⟨x,y⟩,hp⟩ := p
    rw [← Submodule.norm_coe,Prod.norm_def]
    change max ‖x‖ ‖y‖ ≤ c * ‖y + (-(r:ℂ)) • x‖
    rw [neg_smul,← sub_eq_add_neg]
    have b := lower x y hp
    apply max_le (b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    calc
      _ ≤ ‖y - (r:ℂ) • x‖ + ‖(r:ℂ) • x‖ := norm_le_norm_sub_add _ _
      _ ≤ (1 + |r| * k) * ‖y - (r:ℂ) • x‖ := by
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
        linarith [mul_le_mul_of_nonneg_left b (abs_nonneg r)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have : IsClosed (H.graph : Set (E × E)) := h.isClosed
  have : CompleteSpace H.graph := IsClosed.completeSpace_coe
  let e := ContinuousLinearEquiv.ofBijective (shift H (-(r:ℂ))) (LinearMap.ker_eq_bot.mpr lo.injective)
    (LinearMap.range_eq_top.mpr (onto h lo))
  exact ⟨e.symm.toContinuousLinearMap,e.apply_symm_apply,e.symm_apply_apply⟩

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
    simp [u,inner_self_eq_norm_sq_to_K,unit,a]
  have hΩ' : ⟪u,Ω⟫_ℂ = 0 := inner_eq_zero_symm.mp hΩ
  have hu : (u,y) ∈ H.graph := by
    simpa [u] using H.graph.sub_mem hp (H.graph.smul_mem a vac)
  have vz : ‖a • Ω‖ ≤ r⁻¹ * ‖z‖ := by
    have b := norm_inner_le_norm (𝕜 := ℂ) Ω z
    rw [show ⟪Ω,z⟫_ℂ = -(r:ℂ)*a by
      simp [z,a,orth],norm_mul,norm_neg,Complex.norm_real,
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
end FromAxioms.EuclideanGap
