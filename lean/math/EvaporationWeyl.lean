import math.WeylConstruction

/-!
# Which incident measurements distinguish pure states?

In a cyclic Gaussian representation over a complex one-particle space,
the expectations of the Weyl displacements separate pure states up to
one overall phase. We prove the scalar commutant using analyticity of
exponential vectors. A projection argument and equality of orbit Gram
matrices then give the assertion for arbitrary input rays.
-/

namespace Theory.EvaporationWeyl
open Filter CyclicIsometry
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

private theorem along {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z c : ℂ) :
    HasDerivAt (fun t : ℝ => f (z + c * t)) (deriv f z * c) 0 := by
  have hd := ((hasDerivAt_id' ((0 : ℝ) : ℂ)).const_mul c).const_add z
  have ht := ((hf _).hasDerivAt.comp _ hd).comp_ofReal
  simpa only [Function.comp_def,Complex.ofReal_zero,mul_zero,add_zero,mul_one] using ht

/-- A holomorphic function with holomorphic complex conjugate is
constant. Compare the derivatives along the two coordinate axes. -/
theorem constant {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z, f z = conj (g z)) (x y : ℂ) : f x = f y := by
  apply is_const_of_deriv_eq_zero hf _ x y
  intro z
  have eq (c : ℂ) : deriv f z * c = conj (deriv g z * c) := by
    have hd := along hf z c
    simp_rw [h] at hd
    exact hd.unique (along hg z c).star
  have h₁ := eq 1
  have hi := eq Complex.I
  rw [mul_one,mul_one] at h₁
  rw [map_mul,Complex.conj_I,← h₁,mul_neg] at hi
  have hz : deriv f z * Complex.I = 0 := by linear_combination hi / 2
  exact (mul_eq_zero.mp hz).resolve_right Complex.I_ne_zero

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

section Entire
variable (e : E → X)
variable (ht : Total e) (he : ∀ f g, ⟪e f,e g⟫_ℂ = Complex.exp ⟪f,g⟫_ℂ)

omit [CompleteSpace X] in
include he in
private theorem on_span (a : E) {v : X} (hv : v ∈ Submodule.span ℂ (Set.range e)) :
    Differentiable ℂ (fun z : ℂ => ⟪v,e (z • a)⟫_ℂ) := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f,rfl⟩ := h
    simp only [he,inner_smul_right]
    fun_prop
  | zero => simp
  | add _ _ _ _ h g =>
    simp only [inner_add_left]
    exact h.add g
  | smul c _ _ h =>
    simp only [inner_smul_left]
    exact h.const_mul _

omit [CompleteSpace X] in
include he in
theorem norm_continuous (a : E) : Continuous (fun z : ℂ => ‖e (z • a)‖) := by
  have eq : (fun z : ℂ => ‖e (z • a)‖) = fun z =>
      Real.sqrt (Complex.exp ⟪z • a,z • a⟫_ℂ).re := by
    funext z
    rw [← he]
    have hr : (⟪e (z • a),e (z • a)⟫_ℂ).re = ‖e (z • a)‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hr,Real.sqrt_sq (norm_nonneg _)]
  rw [eq]
  fun_prop

include ht he in
theorem entire (a : E) (v : X) : Differentiable ℂ (fun z : ℂ => ⟪v,e (z • a)⟫_ℂ) := by
  let P := Submodule.span ℂ (Set.range e)
  have hp : P.topologicalClosure = ⊤ := full ht P.isClosed_topologicalClosure
    (fun f => P.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self _)))
  have hv : v ∈ closure (P : Set X) := by
    rw [← P.topologicalClosure_coe,hp]
    trivial
  obtain ⟨w,hw,hl⟩ := mem_closure_iff_seq_limit.mp hv
  have hu : TendstoLocallyUniformly (fun (n : ℕ) (z : ℂ) => ⟪w n,e (z • a)⟫_ℂ)
      (fun z => ⟪v,e (z • a)⟫_ℂ) atTop := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε z
    let F := fun y : ℂ => ‖e (y • a)‖
    let C := F z + 1
    have hc : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
    have hs : {y | F y < C} ∈ 𝓝 z :=
      (norm_continuous e he a).continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    refine ⟨_,hs,?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp hl) (ε / C) (div_pos hε hc)] with n hn y hy
    rw [dist_comm,dist_eq_norm,← inner_sub_left]
    apply lt_of_le_of_lt (norm_inner_le_norm _ _)
    rw [dist_eq_norm] at hn
    exact (mul_le_mul_of_nonneg_left (le_of_lt hy) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ hc).mp hn)
  exact differentiableOn_univ.mp (hu.tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun n => (on_span e he a (hw n)).differentiableOn) isOpen_univ)

end Entire

/-- The standard displacement algebra on a cyclic Gaussian vacuum.
There is no assumption that the representation is irreducible. -/
structure Boson (E X : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] where
  Ω : X
  W : E → X →L[ℂ] X
  zero : W 0 = 1
  adjoint : ∀ f, (W f).adjoint = W (-f)
  law : ∀ f g, W f * W g =
    Complex.exp ((⟪g,f⟫_ℂ - ⟪f,g⟫_ℂ) / 2) • W (f + g)
  gaussian : ∀ f, ⟪Ω,W f Ω⟫_ℂ = Complex.exp (-⟪f,f⟫_ℂ / 2)
  cyclic : Total (fun f => W f Ω)

/-- Use the existing construction of the Weyl operators. A total
normalized Gaussian family suffices as free-field input. -/
theorem from_gram (a : E → X) (ht : Total a)
    (ha : ∀ f g, ⟪a f,a g⟫_ℂ =
      Complex.exp (-(⟪f,f⟫_ℂ + ⟪g,g⟫_ℂ) / 2 + ⟪f,g⟫_ℂ)) :
    ∃ B : Boson E X, B.Ω = a 0 := by
  let C : E →+ E →+ ℂ := {
    toFun := fun f => {toFun := fun g => ⟪f,g⟫_ℂ
                       map_zero' := inner_zero_right _
                       map_add' := fun _ _ => inner_add_right _ _ _}
    map_zero' := by ext; simp
    map_add' := by intros; ext; exact inner_add_left _ _ _
  }
  have hs : ∀ f g, C g f = conj (C f g) := fun f g => (inner_conj_symm g f).symm
  obtain ⟨W,h₀,hstar,hm,hv,hc⟩ := WeylConstruction.vacuum C hs a ht ha
  refine ⟨⟨a 0,W,h₀,?_,?_,hv,hc⟩,rfl⟩
  · intro f
    rw [← ContinuousLinearMap.star_eq_adjoint,hstar]
  · intro f g
    rw [hm,← WeylConstruction.phase_eq C hs]
    rfl

namespace Boson
variable (B : Boson E X)

def vector (f : E) := Complex.exp (⟪f,f⟫_ℂ / 2) • B.W f B.Ω

theorem vacuum : B.vector 0 = B.Ω := by simp [vector,B.zero]

theorem paired (f g : E) (x y : X) :
    ⟪B.W f x,B.W g y⟫_ℂ =
      Complex.exp ((⟪g,-f⟫_ℂ - ⟪-f,g⟫_ℂ) / 2) * ⟪x,B.W (-f + g) y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,B.adjoint]
  change ⟪x,(B.W (-f) * B.W g) y⟫_ℂ = _
  rw [B.law,smul_apply,inner_smul_right]

theorem gram (f g : E) : ⟪B.vector f,B.vector g⟫_ℂ = Complex.exp ⟪f,g⟫_ℂ := by
  rw [vector,vector,inner_smul_left,inner_smul_right,B.paired,B.gaussian,
    ← Complex.exp_conj,map_div₀,map_ofNat,inner_conj_symm]
  simp only [inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,← Complex.exp_add]
  congr 1
  ring

theorem total : Total B.vector := by
  intro x hx
  apply B.cyclic x
  intro f
  have hg := hx f
  rw [vector,inner_smul_left,← Complex.exp_conj] at hg
  exact (mul_eq_zero.mp hg).resolve_left (Complex.exp_ne_zero _)

theorem left (f : E) (x : X) : ⟪x,B.vector f⟫_ℂ =
    Complex.exp (⟪f,f⟫_ℂ / 2) * ⟪x,B.W f B.Ω⟫_ℂ := by rw [vector,inner_smul_right]

/-- The same matrix element is holomorphic and antiholomorphic on
every complex line through the vacuum. -/
theorem vacuum_scalar (A : X →L[ℂ] X) (ha : ∀ f x, A (B.W f x) = B.W f (A x)) :
    A B.Ω = ⟪B.Ω,A B.Ω⟫_ℂ • B.Ω := by
  have flip (f : E) :
      ⟪A.adjoint B.Ω,B.vector f⟫_ℂ = conj ⟪A B.Ω,B.vector (-f)⟫_ℂ := by
    rw [B.left,B.left,ContinuousLinearMap.adjoint_inner_left,ha,
      ← ContinuousLinearMap.adjoint_inner_left,B.adjoint,map_mul,inner_conj_symm,
      inner_neg_left,inner_neg_right,neg_neg,← Complex.exp_conj,map_div₀,map_ofNat,
      inner_conj_symm]
  have he (f : E) : ⟪B.vector f,A B.Ω⟫_ℂ = ⟪B.Ω,A B.Ω⟫_ℂ := by
    have h := constant
      (entire _ B.total B.gram f (A B.Ω))
      (entire _ B.total B.gram (-f) (A.adjoint B.Ω))
      (fun z => by rw [smul_neg,flip,neg_neg,starRingEnd_self_apply]) 1 0
    rw [one_smul,zero_smul,B.vacuum] at h
    rw [← inner_conj_symm, h, inner_conj_symm]
  apply sub_eq_zero.mp
  apply B.total
  intro f
  have hv : ⟪B.vector f,B.Ω⟫_ℂ = 1 := by
    rw [← B.vacuum,B.gram,inner_zero_right,Complex.exp_zero]
  rw [inner_sub_right,inner_smul_right,hv,mul_one,he,sub_self]

/-- Every bounded operator commuting with all displacements is
scalar. The proof uses only the Gaussian kernel and cyclicity. -/
theorem scalar (A : X →L[ℂ] X) (ha : ∀ f x, A (B.W f x) = B.W f (A x)) :
    ∃ c : ℂ, ∀ x, A x = c • x := by
  let c := ⟪B.Ω,A B.Ω⟫_ℂ
  have h : A = c • (1 : X →L[ℂ] X) := by
    apply WeylConstruction.determine _ B.cyclic
    intro f
    rw [ha, B.vacuum_scalar A ha, map_smul]
    rfl
  exact ⟨c,fun x => DFunLike.congr_fun h x⟩

theorem compose (f g : E) (v : X) : B.W f (B.W g v) =
    Complex.exp ((⟪g,f⟫_ℂ - ⟪f,g⟫_ℂ) / 2) • B.W (f + g) v := by
  change (B.W f * B.W g) v = _
  rw [B.law]
  rfl

def orbit (v : X) := Submodule.span ℂ (Set.range fun f => B.W f v)

theorem invariant (v : X) (f : E) (x : X) (hx : x ∈ (B.orbit v).topologicalClosure) :
    B.W f x ∈ (B.orbit v).topologicalClosure := by
  let P := B.orbit v
  suffices P.topologicalClosure ≤ P.topologicalClosure.comap (B.W f).toLinearMap from this hx
  refine P.topologicalClosure_minimal (Submodule.span_le.mpr ?_)
    (P.isClosed_topologicalClosure.preimage (B.W f).continuous)
  rintro _ ⟨g,rfl⟩
  change B.W f (B.W g v) ∈ P.topologicalClosure
  rw [B.compose]
  exact P.topologicalClosure.smul_mem _ (P.le_topologicalClosure
    (Submodule.subset_span ⟨_,rfl⟩))

theorem any_cyclic {v : X} (hv : v ≠ 0) : Total (fun f => B.W f v) := by
  let P := (B.orbit v).topologicalClosure
  let : CompleteSpace P := (B.orbit v).isClosed_topologicalClosure.completeSpace_coe
  have h (f : E) (x : X) : P.starProjection (B.W f x) = B.W f (P.starProjection x) := by
    refine P.eq_starProjection_of_mem_of_inner_eq_zero (B.invariant v f _ (P.starProjection_apply_mem x)) ?_
    intro y hy
    rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,B.adjoint]
    exact P.starProjection_inner_eq_zero x _ (B.invariant v (-f) y hy)
  obtain ⟨c,hc⟩ := B.scalar P.starProjection h
  have hmem : v ∈ P := by
    have hg : B.W 0 v ∈ P := (B.orbit v).le_topologicalClosure (Submodule.subset_span ⟨0,rfl⟩)
    simpa only [B.zero,one_apply_eq_self] using hg
  intro x hx
  have hx' : x ∈ Pᗮ := by
    have hz : (P : Set X) ⊆ {y | ⟪y,x⟫_ℂ = 0} := by
      apply closure_minimal _ (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
      intro y hy
      change y ∈ Submodule.span ℂ (Set.range fun f => B.W f v) at hy
      change ⟪y,x⟫_ℂ = 0
      induction hy using Submodule.span_induction with
      | mem _ h' => obtain ⟨f,rfl⟩ := h'; exact hx f
      | zero => rw [inner_zero_left]
      | add _ _ _ _ a b => rw [inner_add_left,a,b,zero_add]
      | smul _ _ _ h' => rw [inner_smul_left,h',mul_zero]
    exact (P.mem_orthogonal x).mpr fun _ hy => hz hy
  have hn : c ≠ 0 := by
    intro hz
    have he := hc v
    rw [P.starProjection_eq_self_iff.mpr hmem,hz,zero_smul] at he
    exact hv he
  have hg := hc x
  rw [P.starProjection_apply_eq_zero_iff.mpr hx'] at hg
  exact (smul_eq_zero.mp hg.symm).resolve_left hn

/-- The full characteristic function on the incoming displacement
algebra distinguishes all distinct pure rays, including phases
between components in orthogonal subspaces. -/
theorem same_ray {v w : X} (hv : v ≠ 0)
    (he : ∀ f, ⟪v,B.W f v⟫_ℂ = ⟪w,B.W f w⟫_ℂ) :
    ∃ c : ℂ, w = c • v := by
  have hg (f g : E) : ⟪B.W f v,B.W g v⟫_ℂ = ⟪B.W f w,B.W g w⟫_ℂ := by
    rw [B.paired,B.paired,he]
  have ht := B.any_cyclic hv
  obtain ⟨U,hu⟩ := extension _ _ ht hg
  have h (f : E) : U.toContinuousLinearMap.comp (B.W f) =
      (B.W f).comp U.toContinuousLinearMap := by
    apply WeylConstruction.determine _ ht
    intro g
    change U (B.W f (B.W g v)) = B.W f (U (B.W g v))
    rw [B.compose,map_smul,hu,hu,B.compose]
  obtain ⟨c,hc⟩ := B.scalar U.toContinuousLinearMap (fun f x => DFunLike.congr_fun (h f) x)
  have h₀ := hu 0
  rw [B.zero,one_apply_eq_self,one_apply_eq_self] at h₀
  exact ⟨c,h₀.symm.trans (hc v)⟩

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
private theorem determine_cross (B : Boson E X) {L M : X →L[ℂ] Y}
    (h : ∀ f, L (B.W f B.Ω) = M (B.W f B.Ω)) : L = M := by
  have he : (L-M).ker = ⊤ := full B.cyclic (L-M).isClosed_ker
    (fun f => by rw [LinearMap.mem_ker]; exact sub_eq_zero.mpr (h f))
  ext x
  have hx : x ∈ (L-M).ker := by rw [he]; trivial
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hx)

/-- Two realizations over the same one-particle space have a single
vacuum-preserving unitary identification. -/
theorem identify (B : Boson E X) (C : Boson E Y) :
    ∃! U : X ≃ₗᵢ[ℂ] Y, U B.Ω = C.Ω ∧ ∀ f x, U (B.W f x) = C.W f (U x) := by
  have hg (f g : E) : ⟪B.W f B.Ω,B.W g B.Ω⟫_ℂ = ⟪C.W f C.Ω,C.W g C.Ω⟫_ℂ := by
    rw [B.paired,C.paired,B.gaussian,C.gaussian]
  obtain ⟨V,hv⟩ := extension _ _ B.cyclic hg
  have hs : Function.Surjective V := LinearMap.range_eq_top.mp
    (full C.cyclic (S := LinearMap.range V.toLinearMap) V.isometry.isClosedEmbedding.isClosed_range
      (fun f => ⟨_,hv f⟩))
  let U := LinearIsometryEquiv.ofSurjective V hs
  have hu (f) : U (B.W f B.Ω) = C.W f C.Ω := hv f
  refine ⟨U,⟨?_,?_⟩,?_⟩
  · simpa only [B.zero,C.zero,one_apply_eq_self] using hu 0
  · intro f
    let T := U.toLinearIsometry.toContinuousLinearMap
    have he : T.comp (B.W f) = (C.W f).comp T := by
      refine determine_cross B ?_
      intro g
      change U (B.W f (B.W g B.Ω)) = C.W f (U (B.W g B.Ω))
      rw [B.compose,map_smul,hu,hu,C.compose]
    exact fun x => DFunLike.congr_fun he x
  · rintro L ⟨hl,hw⟩
    ext x
    exact CyclicIsometry.determine B.cyclic (A := L.toLinearIsometry)
      (B := U.toLinearIsometry) (fun f => (hw f B.Ω).trans
        ((congrArg (C.W f) hl).trans (hu f).symm)) x

/-- Relative phases between different incident inputs are determined
by the off-diagonal measurements. There is only a global phase left. -/
theorem phase_unique (B : Boson E X)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : H} (ha : ‖a‖ = 1) (U V : H →ₗᵢ[ℂ] X)
    (h : ∀ f ψ χ, ⟪U ψ,B.W f (U χ)⟫_ℂ = ⟪V ψ,B.W f (V χ)⟫_ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ, U ψ = c • V ψ := by
  have hu : U a ≠ 0 := by
    intro he
    have hn := U.norm_map a
    rw [he,norm_zero,ha] at hn
    exact zero_ne_one hn
  obtain ⟨d,hd⟩ := B.same_ray hu (fun f => h f a a)
  refine ⟨conj d,?_,?_⟩
  · have he := congrArg norm hd
    rw [V.norm_map,norm_smul,U.norm_map,ha,mul_one] at he
    simpa only [RCLike.norm_conj] using he.symm
  · intro ψ
    apply sub_eq_zero.mp
    apply B.any_cyclic hu
    intro f
    rw [inner_eq_zero_symm,inner_sub_left,inner_smul_left,starRingEnd_self_apply,h,
      hd,map_smul,inner_smul_right,sub_self]

end Boson
end
end Theory.EvaporationWeyl
