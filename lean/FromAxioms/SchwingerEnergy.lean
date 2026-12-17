import FromAxioms.SchwingerSpace

/-!
# Spectrum of the reconstructed Hamiltonian

Control the full graph norm away from the real axis. The conjugate
spectral parameter controls the orthogonal complement of the range.
This upgrades the real energy estimate to a statement about the complex
resolvent, including the vacuum eigenvalue.
-/
namespace FromAxioms.SchwingerEnergy
open StoneCayley (shift)
open EuclideanGap (spectrum Resolvent)
open SmearFourth (Weak)
open SchwingerSpace (space Ω H spec)
open scoped InnerProductSpace ComplexConjugate
noncomputable section

section Resolvent
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {B : E →ₗ.[ℂ] E}

theorem lower (a : IsSelfAdjoint B) {z : ℂ} (p : z.im ≠ 0) {x y : E} (h : (x,y) ∈ B.graph) :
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

theorem closed_bound (a : IsSelfAdjoint B) {z : ℂ} (p : z.im ≠ 0) :
    ∃ k, AntilipschitzWith k (shift B (-z)) := by
  let k := |z.im|⁻¹
  let c := max k (1 + ‖z‖ * k)
  refine ⟨⟨c,by unfold c k; positivity⟩,ContinuousLinearMap.antilipschitz_of_bound _ ?_⟩
  rintro ⟨⟨x,y⟩,h⟩
  rw [← Submodule.norm_coe,Prod.norm_def]
  change max ‖x‖ ‖y‖ ≤ c * ‖y + (-z) • x‖
  rw [neg_smul,← sub_eq_add_neg]
  have b := lower a p h
  apply max_le (b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  calc
    _ ≤ ‖y - z • x‖ + ‖z • x‖ := norm_le_norm_sub_add _ _
    _ ≤ (1 + ‖z‖ * k) * ‖y - z • x‖ := by
      rw [norm_smul,add_mul,one_mul,mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left b (norm_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

theorem nonreal (a : IsSelfAdjoint B) {z : ℂ} (p : z.im ≠ 0) : Resolvent B z := by
  obtain ⟨k,h⟩ := closed_bound a p
  have : IsClosed (B.graph : Set (E × E)) := a.isClosed
  have : CompleteSpace B.graph := IsClosed.completeSpace_coe
  let S := LinearMap.range (shift B (-z)).toLinearMap
  have : IsClosed (S : Set E) := h.isClosed_range (shift B (-z)).uniformContinuous
  have : CompleteSpace S := IsClosed.completeSpace_coe
  have v : Sᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have d := LinearPMap.adjoint_graph_eq_graph_adjoint a.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp a] at d
    have g : (x,conj z • x) ∈ B.graph := by
      rw [d,Submodule.mem_adjoint_iff]
      intro u w e
      have j := (S.mem_orthogonal x).mp hx _ ⟨⟨(u,w),e⟩,rfl⟩
      change ⟪w + (-z) • u,x⟫_ℂ = 0 at j
      rw [inner_smul_right]
      rw [inner_add_left,inner_smul_left,map_neg,neg_mul,← sub_eq_add_neg] at j
      exact j
    have m := lower a (z := conj z) (by simpa using p) g
    rw [sub_self,norm_zero,mul_zero] at m
    exact norm_le_zero_iff.mp m
  let e := ContinuousLinearEquiv.ofBijective (shift B (-z)) (LinearMap.ker_eq_bot.mpr h.injective)
    (Submodule.orthogonal_eq_bot_iff.mp v)
  exact ⟨e.symm.toContinuousLinearMap,e.apply_symm_apply,e.symm_apply_apply⟩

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

end Resolvent

variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

theorem massive : 0 ∈ spec ht hs ∧
    ∀ z ∈ spec ht hs, z = 0 ∨ ∃ r : ℝ, 1/16 ≤ r ∧ z = (r:ℂ) := by
  refine ⟨@eigenvalue (space ht hs) (space ht hs).normedAddCommGroup
    (space ht hs).innerProductSpace (H ht hs) (Ω ht hs)
    (SchwingerSpace.normalized ht hs) (SchwingerSpace.gap ht hs).1,fun z h => ?_⟩
  have p : z.im = 0 := by
    by_contra q
    exact h (@nonreal (space ht hs) (space ht hs).normedAddCommGroup
      (space ht hs).innerProductSpace (SchwingerSpace.complete ht hs) (H ht hs)
      (HeatGenerator.self_adjoint (SchwingerSpace.flow ht hs)) z q)
  have e : z = (z.re:ℂ) := Complex.ext rfl p
  rw [e] at h
  rcases SchwingerSpace.spectrum ht hs h with u|u
  · exact Or.inl (e.trans (by rw [u,Complex.ofReal_zero]))
  exact Or.inr ⟨z.re,u,e⟩

end
end FromAxioms.SchwingerEnergy
