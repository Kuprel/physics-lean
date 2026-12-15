import FromAxioms.LittleCyclic

/-!
# Schur's lemma for irreducible unitary actions

If a commuting self-adjoint operator had two spectral values, continuous
functions supported on opposite sides of their midpoint would give
two nonzero commuting operators whose product vanishes. The kernel of
the first would contradict irreducibility. No finite dimension is assumed.
-/

namespace FromAxioms.UnitarySchur
open LittleCyclic
noncomputable section

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] {V : Unitary G H}

abbrev op (V : Unitary G H) (g : G) := (V g).toContinuousLinearEquiv.toContinuousLinearMap

omit [Nontrivial H] in
theorem injective (cyc : Cyclic V) (A : H →L[ℂ] H) (a : ∀ g, Commute A (op V g))
    (n : A ≠ 0) : Function.Injective A := by
  have inv (g : G) (x : H) (hx : x ∈ LinearMap.ker A.toLinearMap) :
      V g x ∈ LinearMap.ker A.toLinearMap := by
    change (A * op V g) x = 0
    rw [(a g).eq,mul_apply_eq_comp,show A x = 0 from hx,map_zero]
  apply (LinearMap.ker_eq_bot (f := A.toLinearMap)).mp
  refine (irreducible cyc _ A.isClosed_ker inv).resolve_right fun h => n ?_
  exact ContinuousLinearMap.ext fun x => show x ∈ LinearMap.ker A.toLinearMap from
    h.symm ▸ Submodule.mem_top

theorem scalar (cyc : Cyclic V) (A : H →L[ℂ] H) (sa : IsSelfAdjoint A)
    (a : ∀ g, Commute A (op V g)) : ∃ c : ℝ, A = c • (1 : H →L[ℂ] H) := by
  have nonzero (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) (hx : x ∈ spectrum ℝ A)
      (n : f x ≠ 0) : cfc f A ≠ 0 := by
    intro z
    rw [← cfc_const_zero ℝ A] at z
    exact n (eqOn_of_cfc_eq_cfc z hf.continuousOn continuousOn_const sa hx)
  have le (x y : ℝ) (hx : x ∈ spectrum ℝ A) (hy : y ∈ spectrum ℝ A) : x ≤ y := by
    by_contra! lt
    obtain ⟨t,u,v⟩ := exists_between lt
    let f (r : ℝ) := max (r-t) 0
    let k (r : ℝ) := max (t-r) 0
    have i := injective cyc (cfc f A) (fun g => sa.commute_cfc (a g) f)
      (nonzero f (by unfold f; fun_prop) x hx (by unfold f; exact (lt_max_of_lt_left (sub_pos.mpr v)).ne'))
    have z : cfc f A * cfc k A = 0 := by
      rw [← cfc_mul f k A (by unfold f; fun_prop) (by unfold k; fun_prop),← cfc_const_zero ℝ A]
      apply cfc_congr
      intro r _
      rcases le_total r t with h|h
      · simp [f,max_eq_right (sub_nonpos.mpr h)]
      · simp [k,max_eq_right (sub_nonpos.mpr h)]
    apply nonzero k (by unfold k; fun_prop) y hy (by unfold k; exact (lt_max_of_lt_left (sub_pos.mpr u)).ne')
    exact ContinuousLinearMap.ext fun w => i (by
      change (cfc f A * cfc k A) w = cfc f A 0
      rw [z,map_zero]; rfl)
  obtain ⟨c,hc⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A sa
  have eq : (spectrum ℝ A).EqOn id (fun _ => c) :=
    fun x hx => le_antisymm (le x c hx hc) (le c x hc hx)
  have e := cfc_congr eq
  rw [cfc_id ℝ A sa,cfc_const c A sa,Algebra.algebraMap_eq_smul_one] at e
  exact ⟨c,e⟩

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem normalize (cyc : Cyclic V) (D : G →* Module.End ℂ K)
    (length : ∀ g x, ‖D g x‖ = ‖x‖)
    (F : H →L[ℂ] K) (ne : ∃ x, F x ≠ 0) (law : ∀ g x, F (V g x) = D g (F x)) :
    ∃ T : H →ₗᵢ[ℂ] K, ∀ g x, T (V g x) = D g (T x) := by
  let B := (ContinuousLinearMap.adjoint F).comp F
  have ip (x y : H) : inner ℂ x (B y) = inner ℂ (F x) (F y) :=
    ContinuousLinearMap.adjoint_inner_right F x _
  have comm (g : G) : Commute B (op V g) := by
    let W : K →ₗᵢ[ℂ] K := ⟨D g,length g⟩
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro w
    obtain ⟨x,rfl⟩ := (V g).surjective w
    change inner ℂ (V g x) (B (V g y)) = inner ℂ (V g x) (V g (B y))
    rw [ip,law,law,(V g).inner_map_map,ip]
    exact W.inner_map_map _ _
  obtain ⟨c,hc⟩ := scalar cyc B F.isPositive_adjoint_comp_self.isSelfAdjoint comm
  have scale (x : H) : ‖F x‖^2 = c * ‖x‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),← ip,hc]
    change (inner ℂ x (c • x)).re = _
    rw [← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]
    exact congrArg (c * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  obtain ⟨x,n⟩ := ne
  have pos : 0 < c := by
    have q := pow_pos (norm_pos_iff.mpr n) 2
    rw [scale] at q
    exact pos_of_mul_pos_left q (sq_nonneg _)
  let T : H →ₗᵢ[ℂ] K := {
    toLinearMap := (Real.sqrt c : ℂ)⁻¹ • F.toLinearMap
    norm_map' := fun y => by
      change ‖(Real.sqrt c : ℂ)⁻¹ • F y‖ = _
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
      rw [mul_pow,inv_pow,Real.sq_sqrt pos.le,scale,inv_mul_cancel_left₀ pos.ne'] }
  refine ⟨T,fun g y => ?_⟩
  change (Real.sqrt c : ℂ)⁻¹ • F (V g y) = D g ((Real.sqrt c : ℂ)⁻¹ • F y)
  rw [map_smul,law]
end
end FromAxioms.UnitarySchur
