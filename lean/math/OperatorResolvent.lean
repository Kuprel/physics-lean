import math.StoneCayley

/-!
# Resolvent bounds for self-adjoint Hamiltonians

The inverse maps into the full graph, with a norm bound. A lower
bound closes the range and the conjugate kernel tests its density.
This argument applies to both gapped and gapless Hamiltonians.
-/
namespace Theory.EuclideanGap
noncomputable section
open StoneCayley (shift)
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {H B : E →ₗ.[ℂ] E} {r : ℝ}

/-- A spectral parameter in the resolvent has a bounded, everywhere
defined inverse into the graph domain. -/
def Resolvent (H : E →ₗ.[ℂ] E) (z : ℂ) : Prop :=
  ∃ R : E →L[ℂ] H.graph,
    (∀ y, shift H (-z) (R y) = y) ∧ (∀ x, R (shift H (-z) x) = x)

def spectrum (H : E →ₗ.[ℂ] E) := {z | ¬ Resolvent H z}

theorem complex_inverse (h : IsSelfAdjoint H) {z : ℂ} {k : ℝ} (hk : 0 ≤ k)
    (lower : ∀ x y : E, (x,y) ∈ H.graph → ‖x‖ ≤ k * ‖y - z • x‖)
    (ker : ∀ x : E, (x,conj z • x) ∈ H.graph → x = 0) :
    Resolvent H z := by
  let c := max k (1 + ‖z‖ * k)
  have lo : AntilipschitzWith ⟨c,hk.trans (le_max_left _ _)⟩ (shift H (-z)) := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    rintro ⟨⟨x,y⟩,hp⟩
    rw [← Submodule.norm_coe,Prod.norm_def]
    change max ‖x‖ ‖y‖ ≤ c * ‖y + (-z) • x‖
    rw [neg_smul,← sub_eq_add_neg]
    have b := lower x y hp
    apply max_le (b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    calc
      _ ≤ ‖y - z • x‖ + ‖z • x‖ := norm_le_norm_sub_add _ _
      _ ≤ (1 + ‖z‖ * k) * ‖y - z • x‖ := by
        rw [norm_smul,add_mul,one_mul,mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left b (norm_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have : IsClosed (H.graph : Set (E × E)) := h.isClosed
  have : CompleteSpace H.graph := IsClosed.completeSpace_coe
  let S := LinearMap.range (shift H (-z)).toLinearMap
  have : IsClosed (S : Set E) := lo.isClosed_range (shift H (-z)).uniformContinuous
  have : CompleteSpace S := IsClosed.completeSpace_coe
  have hs : Sᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply ker
    have d := LinearPMap.adjoint_graph_eq_graph_adjoint h.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp h] at d
    rw [d,Submodule.mem_adjoint_iff]
    intro u w e
    have j := (S.mem_orthogonal x).mp hx _ ⟨⟨(u,w),e⟩,rfl⟩
    change ⟪w + (-z) • u,x⟫_ℂ = 0 at j
    rw [inner_smul_right]
    rw [inner_add_left,inner_smul_left,map_neg,neg_mul,← sub_eq_add_neg] at j
    exact j
  let e := ContinuousLinearEquiv.ofBijective (shift H (-z))
    (LinearMap.ker_eq_bot.mpr lo.injective) (Submodule.orthogonal_eq_bot_iff.mp hs)
  exact ⟨e.symm.toContinuousLinearMap,e.apply_symm_apply,e.symm_apply_apply⟩

theorem invert (h : IsSelfAdjoint H) {k : ℝ} (hk : 0 ≤ k)
    (lower : ∀ x y : E, (x,y) ∈ H.graph → ‖x‖ ≤ k * ‖y - (r:ℂ) • x‖) :
    Resolvent H r := by
  apply complex_inverse h hk lower
  intro x e
  rw [Complex.conj_ofReal] at e
  have a := lower _ _ e
  rw [sub_self,norm_zero,mul_zero] at a
  exact norm_le_zero_iff.mp a

theorem imaginary_estimate (a : IsSelfAdjoint B) {z : ℂ} (p : z.im ≠ 0) {x y : E} (h : (x,y) ∈ B.graph) :
    ‖x‖ ≤ |z.im|⁻¹ * ‖y - z • x‖ := by
  rw [le_inv_mul_iff₀ (abs_pos.mpr p)]
  by_cases e : x = 0
  · rw [e,norm_zero,mul_zero]; exact norm_nonneg _
  have i : (⟪x,y⟫_ℂ).im = 0 := by
    have m : conj ⟪x,y⟫_ℂ = ⟪x,y⟫_ℂ :=
      (inner_conj_symm y x).trans (StoneCayley.orthogonal a x y h)
    exact Complex.conj_eq_iff_im.mp m
  have g : ⟪x,x⟫_ℂ = ((‖x‖^2:ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr e)
  refine le_trans ?_ ((Complex.abs_im_le_norm _).trans
    (norm_inner_le_norm (𝕜 := ℂ) x (y-z • x)))
  rw [inner_sub_right,inner_smul_right,g,Complex.sub_im,i,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,zero_sub,abs_neg,abs_mul,
    abs_of_nonneg (sq_nonneg ‖x‖)]
  exact le_of_eq (by ring)

theorem nonreal (a : IsSelfAdjoint B) {z : ℂ} (p : z.im ≠ 0) : Resolvent B z := by
  apply complex_inverse a (k := |z.im|⁻¹) (by positivity)
    (fun _ _ e => imaginary_estimate a p e)
  intro x e
  have m := imaginary_estimate a (z := conj z) (by simpa using p) e
  rw [sub_self,norm_zero,mul_zero] at m
  exact norm_le_zero_iff.mp m

theorem negative (a : IsSelfAdjoint B)
    (n : ∀ {x y}, (x,y) ∈ B.graph → 0 ≤ (⟪x,y⟫_ℂ).re)
    (hr : r < 0) : Resolvent B r := by
  have d : 0 < -r := neg_pos.mpr hr
  apply EuclideanGap.invert a (k := (-r)⁻¹) (by positivity)
  intro x y e
  rw [le_inv_mul_iff₀ d]
  by_cases a : x = 0
  · rw [a,norm_zero,mul_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr a)
  apply le_trans _ ((Complex.re_le_norm _).trans
    (norm_inner_le_norm (𝕜 := ℂ) x (y - (r:ℂ) • x)))
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
  change ‖x‖ * (-r * ‖x‖) ≤ (⟪x,y⟫_ℂ - (r:ℂ)*(‖x‖:ℂ)^2).re
  simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re]
  linarith only [n e]

theorem nonnegative_spectrum (a : IsSelfAdjoint B)
    (n : ∀ {x y}, (x,y) ∈ B.graph → 0 ≤ (⟪x,y⟫_ℂ).re)
    {z : ℂ} (h : z ∈ spectrum B) : z.im = 0 ∧ 0 ≤ z.re := by
  have p : z.im = 0 := Classical.byContradiction fun u => h (nonreal a u)
  refine ⟨p,le_of_not_gt fun u => ?_⟩
  have e : z = (z.re : ℂ) := Complex.ext rfl p
  exact h (e.symm ▸ (negative a n u : Resolvent B z.re))

theorem real_spectrum (a : IsSelfAdjoint B)
    (n : ∀ {x y}, (x,y) ∈ B.graph → 0 ≤ (⟪x,y⟫_ℂ).re)
    {δ : ℝ} (g : ∀ r ∈ Set.Ioo (0:ℝ) δ, (r:ℂ) ∉ spectrum B)
    {r : ℝ} (h : (r:ℂ) ∈ spectrum B) : r = 0 ∨ δ ≤ r := by
  have p : 0 ≤ r := (nonnegative_spectrum a n h).2
  rcases p.eq_or_lt with e|e
  · exact Or.inl e.symm
  exact Or.inr (le_of_not_gt fun b => g r ⟨e,b⟩ h)

omit [CompleteSpace E] in
theorem eigenvalue {o : E} (n : ‖o‖ = 1) (h : (o,0) ∈ B.graph) : 0 ∈ spectrum B := by
  rintro ⟨R,_,p⟩
  have a := p ⟨(o,0),h⟩
  have z : shift B (-0) ⟨(o,0),h⟩ = 0 := by
    change (0:E) + (-(0:ℂ)) • o = 0
    simp
  rw [z,map_zero] at a
  have e : 0 = o := congrArg (fun x : B.graph => x.val.1) a
  rw [← e,norm_zero] at n
  exact zero_ne_one n

end
end Theory.EuclideanGap
