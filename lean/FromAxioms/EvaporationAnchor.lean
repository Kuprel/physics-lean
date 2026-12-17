import FromAxioms.EvaporationIncoming

/-!
# A single column of the late radiation kernel

Fix a unit input a and a unit outgoing test vector x with unit
transition probability. The corresponding column is a contraction
V. Norm saturation on any other input gives its whole row of the
kernel and reduces its remnant test to that of a. The contraction
and the row identities do not assume recovery.
-/

namespace FromAxioms.EvaporationAnchor
open Filter EvaporationDynamics EvaporationIncoming EvaporationOrder EvaporationRecords
open EvaporationTests EvaporationScattering EvaporationEndpoint
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] {D : Theory H K J}

theorem channel (hc : KernelCauchy Procedure.cutoffFirst.tail D.emission) :
    Channel (late D) :=
  channel_of_limit _ (matrix D.emission hc)
    (.of_forall fun z => (D.emission z).radiation_channel)
    (fun ψ χ y => ⟨‖ψ‖ * (‖χ‖ * ‖y‖), .of_forall fun z x =>
      (D.emission z).radiation_bound ψ χ x y⟩)

theorem column (hc : KernelCauchy Procedure.cutoffFirst.tail D.emission) (χ : H) (z : K) :
    ∃ V : H →L[ℂ] K, ∀ ψ y, late D ψ χ y z = ⟪y,V ψ⟫_ℂ := by
  obtain ⟨A,hA⟩ := (channel hc).columns χ z
  have hb (ψ : H) : ‖A ψ‖ ≤ ‖χ‖ * ‖z‖ * ‖ψ‖ := by
    by_cases hz : A ψ = 0
    · rw [hz,norm_zero]; positivity
    have ht : ‖late D ψ χ (A ψ) z‖ ≤ ‖ψ‖ * (‖χ‖ * ‖z‖) * ‖A ψ‖ :=
      le_of_tendsto (matrix _ hc ψ χ (A ψ) z).norm (.of_forall fun n =>
        (D.emission n).radiation_bound _ _ _ _)
    rw [hA] at ht
    have hh := (Complex.re_le_norm _).trans ht
    have he : (⟪A ψ,A ψ⟫_ℂ).re = ‖A ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [he,sq,mul_comm ‖ψ‖] at hh
    exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hz)
  exact ⟨A.mkContinuous _ hb,hA⟩

structure Column (D : Theory H K J) (a : H) (x : K) where
  V : H →L[ℂ] K
  unit : ‖a‖ = 1
  normalized : ‖x‖ = 1
  hit : late D a a x x = 1
  cauchy : KernelCauchy Procedure.cutoffFirst.tail D.emission
  entry : ∀ ψ y, late D ψ a y x = ⟪y,V ψ⟫_ℂ

namespace Column
variable {a : H} {x : K} (C : Column D a x)

theorem exists_of_hit (hc : KernelCauchy Procedure.cutoffFirst.tail D.emission)
    (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (h : late D a a x x = 1) : Nonempty (Column D a x) := by
  obtain ⟨V,hV⟩ := column hc a x
  exact ⟨V,ha,hx,h,hc,hV⟩

include C in
theorem hidden_unit : Tendsto (fun z => ‖(D.emission z).slice a x‖ ^ 2)
    Procedure.cutoffFirst.tail (𝓝 1) := by
  have ht := (Complex.continuous_re.tendsto _).comp (matrix _ C.cauchy a a x x)
  change Tendsto _ _ (𝓝 (late D a a x x).re) at ht
  rw [C.hit,Complex.one_re] at ht
  apply ht.congr'
  filter_upwards with z
  dsimp only [Function.comp_apply]
  rw [← (D.emission z).gram]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem defect (ψ : H) :
    Tendsto (fun z => (D.emission z).mismatch ((D.emission z).slice a x) ψ (C.V ψ))
      Procedure.cutoffFirst.tail (𝓝 (‖ψ‖ ^ 2 - ‖C.V ψ‖ ^ 2)) := by
  have hr := (Complex.continuous_re.tendsto _).comp (matrix _ C.cauchy ψ a (C.V ψ) x)
  change Tendsto _ _ (𝓝 (late D ψ a (C.V ψ) x).re) at hr
  have he : (⟪C.V ψ,C.V ψ⟫_ℂ).re = ‖C.V ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [C.entry,he] at hr
  have ht := ((hr.const_mul 2).const_sub (‖ψ‖ ^ 2)).add (C.hidden_unit.mul_const (‖C.V ψ‖ ^ 2))
  rw [show ‖ψ‖ ^ 2 - 2 * ‖C.V ψ‖ ^ 2 + 1 * ‖C.V ψ‖ ^ 2 =
    ‖ψ‖ ^ 2 - ‖C.V ψ‖ ^ 2 by ring] at ht
  apply ht.congr'
  filter_upwards with z
  rw [Emission.mismatch_eq,Emission.gram]
  rfl

theorem contraction (ψ : H) : ‖C.V ψ‖ ≤ ‖ψ‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| sub_nonneg.mp <|
    ge_of_tendsto (C.defect ψ) (.of_forall fun z => (D.emission z).mismatch_nonneg _ _ _)

theorem aligned {ψ : H} {y : K} (hu : ‖ψ‖ = 1) (hy : ‖y‖ = 1)
    (hh : late D ψ a y x = 1) : C.V ψ = y := by
  have hc := C.contraction ψ
  rw [hu] at hc
  have he : RCLike.re ⟪y,C.V ψ⟫_ℂ = 1 := by rw [← C.entry,hh]; rfl
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  rw [norm_sub_sq (𝕜 := ℂ),he,hy]
  have hb := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hc
  linarith

theorem maps : C.V a = x := C.aligned C.unit C.normalized C.hit

/-- Saturation on a single input controls its row against every
other input. This includes arbitrary off-diagonal matrix elements. -/
theorem row {ψ : H} (hp : ‖C.V ψ‖ = ‖ψ‖) (χ : H) (y z : K) :
    late D ψ χ y z = ⟪y,C.V ψ⟫_ℂ * ⟪C.V χ,z⟫_ℂ := by
  have hm := C.defect ψ
  rw [hp,sub_self] at hm
  have ht : Tendsto (fun s => (D.emission s).radiation ψ χ y z -
      ⟪y,C.V ψ⟫_ℂ * (D.emission s).radiation a χ x z)
      Procedure.cutoffFirst.tail (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hz := (hm.sqrt.const_mul ‖y‖).const_mul (‖z‖ * ‖χ‖)
    rw [Real.sqrt_zero,mul_zero,mul_zero] at hz
    refine tendsto_const_nhds.squeeze hz (fun _ => norm_nonneg _) ?_
    intro s
    dsimp only
    rw [← (D.emission s).gram,← Emission.gram,← inner_smul_right,← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul ((D.emission s).slice_bound χ z)
      ((D.emission s).slice_distance _ _ _ _) (norm_nonneg _) (by positivity))
  have hf := matrix _ C.cauchy
  have he := sub_eq_zero.mp (tendsto_nhds_unique
    ((hf ψ χ y z).sub ((hf a χ x z).const_mul ⟪y,C.V ψ⟫_ℂ)) ht)
  have ha : late D a χ x z = ⟪C.V χ,z⟫_ℂ := by
    rw [(channel C.cauchy).adjoint,C.entry,inner_conj_symm]
  exact he.trans (congrArg (⟪y,C.V ψ⟫_ℂ * ·) ha)

theorem anchored (χ : H) (y z : K) :
    late D a χ y z = ⟪y,x⟫_ℂ * ⟪C.V χ,z⟫_ℂ := by
  rw [C.row (ψ := a) (by rw [C.maps,C.unit,C.normalized]),C.maps]

theorem saturated {ψ : H} (hp : ‖C.V ψ‖ = ‖ψ‖) :
    C.V.adjoint (C.V ψ) = ψ := by
  have hv : ‖C.V‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => (C.contraction v).trans_eq (one_mul _).symm
  have hu : ‖C.V.adjoint (C.V ψ)‖ ≤ ‖ψ‖ := by
    refine (C.V.adjoint.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map,hp]
    exact mul_le_of_le_one_left (norm_nonneg _) hv
  have he : RCLike.re ⟪C.V.adjoint (C.V ψ),ψ⟫_ℂ = ‖ψ‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_left,← hp]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  rw [norm_sub_sq (𝕜 := ℂ),he]
  linarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hu]

theorem saturated_iff (ψ : H) : ‖C.V ψ‖ = ‖ψ‖ ↔ C.V.adjoint (C.V ψ) = ψ := by
  refine ⟨C.saturated,fun h => ?_⟩
  have h' := congrArg (fun x => ⟪x,ψ⟫_ℂ) h
  change ⟪C.V.adjoint (C.V ψ),ψ⟫_ℂ = ⟪ψ,ψ⟫_ℂ at h'
  rw [ContinuousLinearMap.adjoint_inner_left] at h'
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re h'

theorem overlap (ψ : H) : ⟪x,C.V ψ⟫_ℂ = ⟪a,ψ⟫_ℂ := by
  have h := C.saturated (ψ := a) (by rw [C.maps,C.unit,C.normalized])
  rw [C.maps] at h
  rw [← ContinuousLinearMap.adjoint_inner_left,h]

end Column

omit [CompleteSpace H] [CompleteSpace K] in
/-- Control localized-object probability by a projection error and
the flag on the anchor. The localized set can change with the cutoff. -/
theorem flag_bound {I : Type} [Fintype I] (T : Emission H K I)
    (ψ a : H) (w : K) {x : K} (hx : ‖x‖ = 1) :
    T.remnant ψ ≤ 2 * T.mismatch (T.slice a x) ψ w + 2 * ‖w‖ ^ 2 * T.remnant a := by
  let d (j : I) := ‖T.branch j ψ - ⟪x,T.branch j a⟫_ℂ • w‖ ^ 2
  have hm : ∑ j ∈ T.remnants, d j ≤ T.mismatch (T.slice a x) ψ w := by
    rw [Emission.mismatch,Fintype.sum_option]
    refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (f := d) (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)
  refine le_trans (b := 2 * (∑ j ∈ T.remnants, d j) + 2 * ‖w‖ ^ 2 * T.remnant a)
    ?_ (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num)) le_rfl)
  rw [Emission.remnant,Emission.remnant,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hn : ‖⟪x,T.branch j a⟫_ℂ • w‖ ≤ ‖T.branch j a‖ * ‖w‖ := by
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa only [hx,one_mul] using norm_inner_le_norm (𝕜 := ℂ) x (T.branch j a)
  have ht := (norm_le_norm_sub_add (T.branch j ψ) (⟪x,T.branch j a⟫_ℂ • w)).trans
    (add_le_add le_rfl hn)
  refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ht).trans ?_
  dsimp only [d]
  nlinarith [sq_nonneg (‖T.branch j ψ - ⟪x,T.branch j a⟫_ℂ • w‖ - ‖T.branch j a‖ * ‖w‖)]

namespace Column
variable {a : H} {x : K} (C : Column D a x)

theorem no_flag {ψ : H} (hp : ‖C.V ψ‖ = ‖ψ‖)
    (ha : Tendsto (fun z => (D.emission z).remnant a) Procedure.cutoffFirst.tail (𝓝 0)) :
    Tendsto (fun z => (D.emission z).remnant ψ) Procedure.cutoffFirst.tail (𝓝 0) := by
  have ht := ((C.defect ψ).const_mul 2).add (ha.const_mul (2 * ‖C.V ψ‖ ^ 2))
  rw [hp,sub_self,mul_zero,mul_zero,add_zero] at ht
  exact tendsto_const_nhds.squeeze ht (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun z => by simpa only [hp] using flag_bound (D.emission z) ψ a (C.V ψ) C.normalized)

variable {I : Injection H K J}

/-- A differentiable orbit through the returned anchor. Purity of
the channel on other inputs is still unknown. The factor c need not
have modulus one. -/
theorem orbit (h : Incoming D I D.prepare) {w : H} (ha : D.incoming.Acts a w) :
    ∃ (c : ℝ → ℂ) (d : ℂ), c 0 = 1 ∧ HasDerivAt c d 0 ∧
      ∀ t, C.V (D.incoming.flow.U t a) = c t • D.outgoing.flow.U t x := by
  let U := D.incoming.flow.U
  let W := D.outgoing.flow.U
  let c (t : ℝ) := ⟪C.V (U (-t) a),W (-t) x⟫_ℂ
  have eq (t : ℝ) (y : K) :
      ⟪W t y,C.V (U t a)⟫_ℂ = ⟪y,x⟫_ℂ * c t := by
    have he := h.covariance C.cauchy t a (U (-t) a) y (W (-t) x)
    dsimp only [U,W] at he
    rw [← D.incoming.flow.add,← D.outgoing.flow.add,add_neg_cancel,
      D.incoming.flow.zero,D.outgoing.flow.zero,C.entry,C.anchored] at he
    exact he
  have hy : ∃ y ∈ D.outgoing.frequency.domain, ⟪y,x⟫_ℂ ≠ 0 := by
    by_contra! hz
    have he : x = 0 := D.outgoing.selfAdjoint.dense_domain.eq_of_inner_right ℂ
      fun y hy => (hz y hy).trans (inner_zero_right _).symm
    simpa only [he,norm_zero,zero_ne_one] using C.normalized
  obtain ⟨y,hy,hn⟩ := hy
  let T := C.V.restrictScalars ℝ
  have ht := T.hasFDerivAt.comp_hasDerivAt 0 ((D.incoming.acts_iff _ _).mp ha)
  change HasDerivAt (fun t => C.V (U t a)) (C.V (-Complex.I • w)) 0 at ht
  have hout := (D.outgoing.acts_iff y (D.outgoing.frequency ⟨_,hy⟩)).mp ⟨hy,rfl⟩
  have hd := (hout.inner ℂ ht).div_const ⟪y,x⟫_ℂ
  have he : (fun t => ⟪D.outgoing.flow.U t y,C.V (U t a)⟫_ℂ / ⟪y,x⟫_ℂ) = c := by
    funext t
    exact (div_eq_iff hn).mpr ((eq t y).trans (mul_comm _ _))
  rw [he] at hd
  refine ⟨c,_,?_,hd,?_⟩
  · simp only [c,U,W,neg_zero,D.incoming.flow.zero,D.outgoing.flow.zero,C.maps,
      inner_self_eq_norm_sq_to_K,C.normalized,RCLike.ofReal_one,one_pow]
  · intro t
    apply ext_inner_left ℂ
    intro v
    obtain ⟨z,rfl⟩ := (W t).surjective v
    change ⟪W t z,C.V (U t a)⟫_ℂ = ⟪W t z,c t • W t x⟫_ℂ
    rw [eq,inner_smul_right,LinearIsometryEquiv.inner_map_map,mul_comm]

include C in
theorem domain (h : Incoming D I D.prepare) {w : H} (ha : D.incoming.Acts a w) :
    x ∈ D.outgoing.frequency.domain := by
  obtain ⟨c,d,h₀,hd,he⟩ := C.orbit h ha
  have hne : c 0 ≠ 0 := by rw [h₀]; exact one_ne_zero
  let T := C.V.restrictScalars ℝ
  have ht := T.hasFDerivAt.comp_hasDerivAt 0 ((D.incoming.acts_iff _ _).mp ha)
  change HasDerivAt (fun t => C.V (D.incoming.flow.U t a)) (C.V (-Complex.I • w)) 0 at ht
  have hi := (hd.inv hne).smul ht
  apply (D.outgoing.domain_iff x).mpr
  refine (hi.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [hd.continuousAt.eventually_ne hne] with t hne'
  change D.outgoing.flow.U t x = (c t)⁻¹ • C.V (D.incoming.flow.U t a)
  rw [he,inv_smul_smul₀ hne']

/-- Mean energy agreement fixes the derivative of the scalar at the
origin. The action of the unbounded generator on the anchor follows.
This still leaves open whether the derivative vector saturates V. -/
theorem frequency (h : Incoming D I D.prepare) {w : H} {u : K}
    (ha : D.incoming.Acts a w) (hx : D.outgoing.Acts x u) (he : ⟪a,w⟫_ℂ = ⟪x,u⟫_ℂ) :
    C.V w = u := by
  obtain ⟨c,d,h₀,hd,heq⟩ := C.orbit h ha
  have hv := (D.incoming.acts_iff _ _).mp ha
  have hu := (D.outgoing.acts_iff _ _).mp hx
  have hi := (hasDerivAt_const (0 : ℝ) a).inner ℂ hv
  have ho := hd.mul ((hasDerivAt_const (0 : ℝ) x).inner ℂ hu)
  have hg : c * (fun t => ⟪x,D.outgoing.flow.U t x⟫_ℂ) =
      (fun t => ⟪a,D.incoming.flow.U t a⟫_ℂ) := by
    funext t
    change c t * ⟪x,D.outgoing.flow.U t x⟫_ℂ = _
    rw [← inner_smul_right,← heq,C.overlap]
  rw [hg] at ho
  have hh := hi.unique ho
  have hn : ⟪x,x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,C.normalized,RCLike.ofReal_one,one_pow]
  simp only [D.incoming.flow.zero,D.outgoing.flow.zero,h₀,hn,one_mul,mul_one,
    inner_zero_left,add_zero,inner_smul_right,he] at hh
  have hz : d = 0 := by linear_combination -hh
  let T := C.V.restrictScalars ℝ
  have ht := T.hasFDerivAt.comp_hasDerivAt 0 hv
  change HasDerivAt (fun t => C.V (D.incoming.flow.U t a)) (C.V (-Complex.I • w)) 0 at ht
  rw [map_smul,show (fun t => C.V (D.incoming.flow.U t a)) = c •
    (fun t => D.outgoing.flow.U t x) from funext heq] at ht
  have hp := ht.unique (hd.smul hu)
  rw [h₀,hz,one_smul,zero_smul,add_zero] at hp
  exact smul_right_injective K (neg_ne_zero.mpr Complex.I_ne_zero) hp

private theorem slope (A : H →L[ℂ] K) {w : H} {u : K}
    (ha : D.incoming.Acts a w) (hx : D.outgoing.Acts x u) (t : ℝ) :
    HasDerivAt (fun s => ⟪D.outgoing.flow.U s x,A (D.incoming.flow.U s a)⟫_ℂ)
      (Complex.I * (⟪D.outgoing.flow.U t u,A (D.incoming.flow.U t a)⟫_ℂ -
        ⟪D.outgoing.flow.U t x,A (D.incoming.flow.U t w)⟫_ℂ)) t := by
  obtain ⟨hi,rfl⟩ := ha
  obtain ⟨ho,rfl⟩ := hx
  let L := A.restrictScalars ℝ
  have ht := L.hasFDerivAt.comp_hasDerivAt t (D.incoming.equation ⟨a,hi⟩ t)
  change HasDerivAt (fun s => A (D.incoming.flow.U s a))
    (A (-Complex.I • D.incoming.flow.U t (D.incoming.frequency ⟨a,hi⟩))) t at ht
  rw [map_smul] at ht
  apply ((D.outgoing.equation ⟨x,ho⟩ t).inner ℂ ht).congr_deriv
  rw [inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,neg_neg]
  ring

/-- Once the anchor and its derivative saturate the same column,
the one-sided time identity holds for every input. Differentiate
after both limits, using covariance to shift the other arm back. -/
theorem intertwines (h : Incoming D I D.prepare) {w : H}
    (ha : D.incoming.Acts a w) (hx : D.outgoing.Acts x (C.V w))
    (hr : ⟪C.V w,x⟫_ℂ = ⟪x,C.V w⟫_ℂ) (hw : ‖C.V w‖ = ‖w‖) (t : ℝ) (ψ : H) :
    C.V (D.incoming.flow.U t ψ) = D.outgoing.flow.U t (C.V ψ) := by
  let U := D.incoming.flow.U
  let W := D.outgoing.flow.U
  have first (χ : H) (z : K) :
      late D (U t a) χ (W t x) z = late D a χ x z := by
    obtain ⟨A,hA⟩ := column C.cauchy χ z
    have hd (s : ℝ) : HasDerivAt (fun r => ⟪W r x,A (U r a)⟫_ℂ) 0 s := by
      have he (v : H) (y : K) :
          ⟪W s y,A (U s v)⟫_ℂ = late D v (U (-s) χ) y (W (-s) z) := by
        have hs := h.covariance C.cauchy s v (U (-s) χ) y (W (-s) z)
        dsimp only [U,W] at hs
        rw [← D.incoming.flow.add,← D.outgoing.flow.add,add_neg_cancel,
          D.incoming.flow.zero,D.outgoing.flow.zero,hA] at hs
        exact hs
      apply (slope A ha hx s).congr_deriv
      change Complex.I * (⟪W s (C.V w),A (U s a)⟫_ℂ - ⟪W s x,A (U s w)⟫_ℂ) = 0
      rw [he,he,C.anchored,C.row hw,hr,sub_self,mul_zero]
    have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [hA,hA]
    simpa only [U,W,D.incoming.flow.zero,D.outgoing.flow.zero] using he
  apply ext_inner_right ℂ
  intro z
  obtain ⟨y,rfl⟩ := (W t).surjective z
  have he := (first (U t ψ) (W t y)).symm.trans (h.covariance C.cauchy t a ψ x y)
  have hn : ⟪x,x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,C.normalized,RCLike.ofReal_one,one_pow]
  rw [C.anchored,C.anchored,hn,one_mul,one_mul] at he
  change ⟪C.V (U t ψ),W t y⟫_ℂ = ⟪W t (C.V ψ),W t y⟫_ℂ
  rw [LinearIsometryEquiv.inner_map_map]
  exact he

end Column
end
end FromAxioms.EvaporationAnchor
