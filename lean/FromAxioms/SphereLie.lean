import FromAxioms.SphereFrame

/-!
# Infinitesimal generators of a transitive compact matrix group

A limit of rescaled logarithms gives a one-parameter subgroup. A local
factorization transverse to the generators gives generation by exponentials.
The same factorization transverse to a stabilizer gives every tangent vector.
-/

namespace FromAxioms.SphereLie
open scoped Matrix.Norms.Operator Topology
open NormedSpace Filter Matrix Set ThreeDimensions Turns
noncomputable section

variable {n : ℕ}
local notation "M" => Matrix (Coord n) (Coord n) ℝ
local notation "V" => Coord n → ℝ
variable {G : Set (Matrix (Coord n) (Coord n) ℝ)} (h : TransitiveRotations G)

def generator (G : Set M) (A : M) := ∀ t : ℝ, exp (t • A) ∈ G

include h

theorem negative {A : M} (ha : exp A ∈ G) : exp (-A) ∈ G := by
  have hc := rotation_transpose_mul (h.rotations ha)
  have he : exp A * exp (-A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have ht := h.transpose_mem _ ha
  rwa [← Matrix.mul_one (exp A)ᵀ, ← he, ← Matrix.mul_assoc, hc, Matrix.one_mul] at ht

theorem power {A : M} (ha : exp A ∈ G) (k : ℕ) : exp ((k : ℝ) • A) ∈ G := by
  rw [Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul]
  induction k with
  | zero => simpa using h.one_mem
  | succ k ih => rw [pow_succ]; exact h.mul_mem _ ih _ ha

theorem generator_limit {ι : Type} {f : Filter ι} [f.NeBot]
    {X : ι → M} {a : ι → ℝ} {A : M} (ha : Tendsto a f atTop)
    (hx : Tendsto (fun i => a i • X i) f (𝓝 A))
    (hm : ∀ᶠ i in f, exp (X i) ∈ G) : generator G A := by
  have pos (t : ℝ) (ht : 0 ≤ t) : exp (t • A) ∈ G := by
    have hl := ((tendsto_nat_floor_mul_div_atTop ht).comp ha).smul hx
    apply h.closed.mem_of_tendsto ((exp_continuous.tendsto _).comp hl)
    filter_upwards [hm, ha.eventually (eventually_gt_atTop 0)] with i hi hi'
    simp only [Function.comp_apply, smul_smul, div_mul_cancel₀ _ hi'.ne']
    exact power h hi _
  intro t
  rcases le_total 0 t with ht | ht
  · exact pos t ht
  · simpa using negative h (pos (-t) (by linarith))

omit h in
theorem exp_deriv (A : M) : HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
  simpa using! hasDerivAt_exp_smul_const A (0 : ℝ)

theorem tangent {f : ℝ → M} {A : M} (hd : HasDerivAt f A 0) (hf : f 0 = 1)
    (hm : ∀ᶠ t in 𝓝 0, f t ∈ G) : generator G A := by
  have he : HasStrictFDerivAt (exp : M → M)
      (ContinuousLinearEquiv.refl ℝ M).toContinuousLinearMap 0 :=
    hasStrictFDerivAt_exp_zero
  let L := he.localInverse exp (ContinuousLinearEquiv.refl ℝ M) 0
  have hL : HasDerivAt (fun t => L (f t)) A 0 := by
    have hh := he.to_localInverse.hasFDerivAt
    rw [NormedSpace.exp_zero, ← hf] at hh
    exact hh.comp_hasDerivAt _ hd
  have hz : L (f 0) = 0 := by
    rw [hf, ← NormedSpace.exp_zero (𝔸 := M)]
    exact he.localInverse_apply_image
  have hs := hL.tendsto_slope_zero_right
  simp only [zero_add, hz, sub_zero] at hs
  apply generator_limit h tendsto_inv_nhdsGT_zero hs
  have he' := he.eventually_right_inverse
  rw [NormedSpace.exp_zero, ← hf] at he'
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hm, hd.continuousAt.eventually he'] with t ht heq
  exact heq.symm ▸ ht

def algebra (h : TransitiveRotations G) : Submodule ℝ M where
  carrier := {A | generator G A}
  zero_mem' := by
    intro t
    simpa using h.one_mem
  add_mem' := by
    intro A B ha hb
    have hd := (exp_deriv A).mul (exp_deriv B)
    simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul] at hd
    exact tangent h hd (by simp) (.of_forall fun t => h.mul_mem _ (ha t) _ (hb t))
  smul_mem' := by
    intro r A ha t
    rw [smul_smul]
    exact ha _

theorem skew {A : M} (ha : A ∈ algebra h) : Aᵀ = -A := by
  have he (t : ℝ) : exp (t • Aᵀ) * exp (t • A) = 1 := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    exact rotation_transpose_mul (h.rotations (ha t))
  have hd := (exp_deriv Aᵀ).fun_mul (exp_deriv A)
  simp only [he, zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at hd
  exact eq_neg_of_add_eq_zero_left (hd.unique (hasDerivAt_const _ _))

theorem conjugate {A R : M} (ha : A ∈ algebra h) (hr : R ∈ G) :
    R * A * Rᵀ ∈ algebra h := by
  apply tangent h (f := fun t : ℝ => R * exp (t • A) * Rᵀ)
  · exact ((exp_deriv A).const_mul _).mul_const _
  · simp [(mem_rotations_iff'.mp (h.rotations hr)).1]
  · exact .of_forall fun t => h.mul_mem _ (h.mul_mem _ hr _ (ha t)) _ (h.transpose_mem R hr)

theorem bracket {A B : M} (ha : A ∈ algebra h) (hb : B ∈ algebra h) :
    A * B - B * A ∈ algebra h := by
  have hd := ((exp_deriv A).mul_const B).fun_mul (exp_deriv (-A))
  have hs := hd.tendsto_slope_zero_right
  simp only [zero_add, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_neg, ← sub_eq_add_neg] at hs
  apply (algebra h).closed_of_finiteDimensional.mem_of_tendsto hs
  refine .of_forall fun t => Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ hb)
  rw [← skew h ha, ← Matrix.transpose_smul, Matrix.exp_transpose]
  exact conjugate h hb (ha t)

omit h in
theorem coordinates {P Q : Submodule ℝ M} (hc : IsCompl P Q) :
    ∃ f g : M → M, Tendsto f (𝓝 1) (𝓝 0) ∧
      (∀ a, f a ∈ P) ∧ (∀ a, g a ∈ Q) ∧
      ∀ᶠ a in 𝓝 1, exp (f a) * exp (g a) = a := by
  let p := (P.projection Q hc).toContinuousLinearMap
  let q := (Q.projection P hc.symm).toContinuousLinearMap
  let F := fun a => exp (p a) * exp (q a)
  have hd (r : M →L[ℝ] M) : HasStrictFDerivAt (fun a => exp (r a)) r 0 := by
    have hh : HasStrictFDerivAt (exp : M → M) (1 : M →L[ℝ] M) (r 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero
    exact (hh.comp _ r.hasStrictFDerivAt).congr_fderiv rfl
  have he : HasStrictFDerivAt F
      (ContinuousLinearEquiv.refl ℝ M).toContinuousLinearMap 0 := by
    apply ((hd p).mul' (hd q)).congr_fderiv
    apply ContinuousLinearMap.ext
    intro x
    simp only [map_zero, NormedSpace.exp_zero, MulOpposite.op_one]
    simp only [_root_.add_apply]
    change (1 : M) * q x + p x * 1 = x
    rw [Matrix.one_mul, Matrix.mul_one]
    rw [add_comm]
    exact Submodule.projection_add_projection_eq_self hc x
  let l := he.localInverse F (ContinuousLinearEquiv.refl ℝ M) 0
  have hf : F 0 = 1 := by simp [F]
  have ht : Tendsto l (𝓝 1) (𝓝 0) := hf ▸ he.localInverse_tendsto
  refine ⟨p ∘ l,q ∘ l,?_,fun _ => Submodule.projection_apply_mem hc _,
    fun _ => Submodule.projection_apply_mem hc.symm _,?_⟩
  · simpa using (p.continuous.tendsto 0).comp ht
  · rw [← hf]
    exact he.eventually_right_inverse

omit h in
theorem normalize_seq {X : ℕ → M} (hz : ∀ j, X j ≠ 0) :
    ∃ A : M, ‖A‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => ‖X (φ j)‖⁻¹ • X (φ j)) atTop (𝓝 A) := by
  have hm (j) : ‖X j‖⁻¹ • X j ∈ Metric.sphere (0 : M) 1 := by
    simp [norm_smul, hz j]
  obtain ⟨A,ha,φ,hφ,ht⟩ := (isCompact_sphere (0 : M) 1).tendsto_subseq hm
  exact ⟨A, by simpa [Metric.mem_sphere] using ha,φ,hφ,ht⟩

/-- Any sequence of small exponentials gives an infinitesimal generator in
a prescribed closed subspace, after normalization and taking a subsequence. -/
theorem extract {P : Submodule ℝ M} {X : ℕ → M} (ht : Tendsto X atTop (𝓝 0))
    (hp : ∀ j, X j ∈ P) (hz : ∀ j, X j ≠ 0) (hx : ∀ j, exp (X j) ∈ G) :
    ∃ A ∈ algebra h, A ∈ P ∧ A ≠ 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => ‖X (φ j)‖⁻¹ • (exp (X (φ j)) - 1)) atTop (𝓝 A) := by
  obtain ⟨A,ha,φ,hφ,hl⟩ := normalize_seq hz
  have h0 := ht.comp hφ.tendsto_atTop
  have hi : Tendsto (fun j => ‖X (φ j)‖⁻¹) atTop atTop := by
    apply tendsto_inv_nhdsGT_zero.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.norm,
      .of_forall fun _ => norm_pos_iff.mpr (hz _)⟩
  refine ⟨A, generator_limit h hi hl (.of_forall fun j => hx _),
    P.closed_of_finiteDimensional.mem_of_tendsto hl (.of_forall fun _ => P.smul_mem _ (hp _)),
    by rintro rfl; simp at ha, φ, hφ, ?_⟩
  have hd := hasFDerivAt_iff_tendsto.mp
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := M)).hasFDerivAt
  have he : Tendsto (fun j => ‖X (φ j)‖⁻¹ •
      (exp (X (φ j)) - 1 - X (φ j))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Function.comp_def, norm_smul] using! hd.comp h0
  simpa [smul_sub] using he.add hl

theorem near_exponential : ∀ᶠ g in 𝓝 (1 : M), g ∈ G → ∃ A ∈ algebra h, exp A = g := by
  obtain ⟨P,hp⟩ := (algebra h).exists_isCompl
  obtain ⟨f,g,ht,hf,hg,he⟩ := coordinates hp.symm
  have h0 : ∀ᶠ X in 𝓝 (0 : M), X ∈ P → exp X ∈ G → X = 0 := by
    by_contra hn
    have hn' : ∃ᶠ X in 𝓝 (0 : M), X ∈ P ∧ exp X ∈ G ∧ X ≠ 0 := by
      simpa only [Filter.not_eventually, not_forall, exists_prop] using hn
    let : FirstCountableTopology M :=
      inferInstanceAs (FirstCountableTopology (Coord n → Coord n → ℝ))
    obtain ⟨X,hX,hm⟩ := exists_seq_forall_of_frequently hn'
    obtain ⟨A,ha,hb,hc,_⟩ := extract h hX (fun i => (hm i).1) (fun i => (hm i).2.2)
      (fun i => (hm i).2.1)
    exact hc (Submodule.disjoint_def.mp hp.disjoint _ ha hb)
  filter_upwards [he, ht.eventually h0] with a ha hb
  intro hm
  have hu : exp (-(g a)) ∈ G := negative h (by simpa using hg a (1 : ℝ))
  rw [← ha] at hm
  have hv := h.mul_mem _ hm _ hu
  rw [Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl (g a)).neg_right,
    add_neg_cancel, NormedSpace.exp_zero, Matrix.mul_one] at hv
  rw [hb (hf a) hv, NormedSpace.exp_zero, Matrix.one_mul] at ha
  exact ⟨_, hg a, ha⟩

/-- A subgroup containing the exponentials contains a neighborhood of the
identity. Its cosets are relatively open, so connectedness gives the claim. -/
theorem generated (S : Submonoid M) (hs : ∀ A ∈ algebra h, exp A ∈ S) :
    ∀ g ∈ G, g ∈ S := by
  let U : Set G := {g | g.val ∈ S}
  have ho (g : G) : ∀ᶠ a : G in 𝓝 g, a ∈ U ↔ g ∈ U := by
    have he := rotation_transpose_mul (h.rotations g.property)
    have h1 : Tendsto (fun a : G => g.valᵀ * a.val) (𝓝 g) (𝓝 1) := by
      simpa only [Pi.mul_apply, he] using! (continuous_const.mul
        (continuous_subtype_val : Continuous (@Subtype.val M (· ∈ G))) :
        Continuous fun a : G => g.valᵀ * a.val).tendsto g
    have h2 : Tendsto (fun a : G => a.valᵀ * g.val) (𝓝 g) (𝓝 1) := by
      simpa only [he] using (show Continuous fun a : G => a.valᵀ * g.val by fun_prop).tendsto g
    have step (x y : G) (ht : ∃ A ∈ algebra h, exp A = x.valᵀ * y.val) (hx : x ∈ U) :
        y ∈ U := by
      obtain ⟨A,hA,heq⟩ := ht
      have hm := S.mul_mem hx (hs A hA)
      rwa [heq, ← Matrix.mul_assoc, (mem_rotations_iff'.mp (h.rotations x.property)).1,
        Matrix.one_mul] at hm
    filter_upwards [h1.eventually (near_exponential h),h2.eventually (near_exponential h)]
      with a ha hb
    exact ⟨step a g (hb (h.mul_mem _ (h.transpose_mem _ a.property) _ g.property)),
      step g a (ha (h.mul_mem _ (h.transpose_mem _ g.property) _ a.property))⟩
  let : PreconnectedSpace G := isPreconnected_iff_preconnectedSpace.mp h.connected.isPreconnected
  have hc : IsClopen U := by
    constructor
    swap
    · exact isOpen_iff_mem_nhds.mpr fun g hg => (ho g).mono fun a ha => ha.mpr hg
    · exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun g hg =>
        (ho g).mono fun a ha => mt ha.mp hg)
  intro g hg
  have he := hc.eq_univ ⟨⟨1,h.one_mem⟩,S.one_mem⟩
  exact (show (⟨g,hg⟩ : G) ∈ U from he.symm ▸ mem_univ _)

omit h in
theorem exp_vector {K : Type} [RCLike K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} {x : ι → K} {r : K} (ha : A *ᵥ x = r • x) :
    exp A *ᵥ x = exp r • x := by
  let e : Matrix ι ι K →ₗ[K] ι → K := (Matrix.mulVecBilin K K).flip x
  have he (j : ℕ) : A ^ j *ᵥ x = r ^ j • x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_smul, ih,
        smul_smul, mul_comm]
  have h1 := (expSeries_hasSum_exp (𝕂 := K) A).map e e.continuous_of_finiteDimensional
  have h2 := (expSeries_hasSum_exp (𝕂 := K) r).smul_const x
  apply h1.unique
  refine h2.congr_fun fun i => ?_
  simp only [Function.comp_apply, expSeries_apply_eq, map_smul]
  change (_ : K) • (A ^ i *ᵥ x) = _
  rw [he,smul_smul,smul_eq_mul]

omit h in
theorem fixed {u : V} {A : M} (ha : A *ᵥ u = 0) : exp A *ᵥ u = u := by
  simpa using exp_vector (show A *ᵥ u = (0 : ℝ) • u by simp [ha])

theorem compact : IsCompact G := by
  have hb : IsCompact {A : M | ∀ i j, A i j ∈ Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite fun _ => isCompact_Icc)
  refine hb.of_isClosed_subset h.closed ?_
  intro A hA i j
  have he := congrArg (fun B : M => B j j) (rotation_transpose_mul (h.rotations hA))
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at he
  have hle := Finset.single_le_sum (f := fun k => A k j * A k j)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  constructor <;> nlinarith

theorem approach (u v : V) (hu : u ⬝ᵥ u = 1) (hv : 0 < v ⬝ᵥ v) (hp : u ⬝ᵥ v = 0) :
    ∃ᶠ g in 𝓝 (1 : M), g ∈ G ∧ g *ᵥ u ≠ u ∧ g *ᵥ u ∈ Submodule.span ℝ {u,v} := by
  let : FirstCountableTopology M :=
    inferInstanceAs (FirstCountableTopology (Coord n → Coord n → ℝ))
  let r (t : ℝ) := Real.sqrt (1 + t ^ 2 * (v ⬝ᵥ v))
  let y (t : ℝ) := (r t)⁻¹ • (u + t • v)
  have hr (t) : 0 < r t := by unfold r; positivity
  have hy (t) : y t ⬝ᵥ y t = 1 := by
    have hs : (r t)^2 = 1 + t ^ 2 * (v ⬝ᵥ v) := Real.sq_sqrt (by positivity)
    simp only [y, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add,
      dotProduct_comm v u, hp, hu, smul_eq_mul]
    have hrt := (hr t).ne'
    field_simp
    nlinarith
  have hc : Continuous y := by
    have hc : Continuous r := by unfold r; fun_prop
    exact (hc.inv₀ (fun t => (hr t).ne')).smul (continuous_const.add
      (continuous_id.smul continuous_const))
  obtain ⟨s,_,hs,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose A hA he using fun j => h.transitive u _ hu (hy (s j))
  obtain ⟨B,hB,φ,hφ,hL⟩ := (compact h).tendsto_subseq hA
  have hb : B *ᵥ u = u := by
    have hl := (show Continuous fun a : M => a *ᵥ u by fun_prop).continuousAt.tendsto.comp hL
    have hh : Tendsto (fun j => y (s (φ j))) atTop (𝓝 u) := by
      simpa [y,r,Function.comp_def] using (hc.tendsto _).comp (ht.comp hφ.tendsto_atTop)
    apply tendsto_nhds_unique _ hh
    simpa only [Function.comp_def, he] using hl
  have hi : Bᵀ *ᵥ u = u := by
    simpa [Matrix.mulVec_mulVec,rotation_transpose_mul (h.rotations hB)] using
      congrArg (fun x => Bᵀ *ᵥ x) hb.symm
  have hl : Tendsto (fun j => A (φ j) * Bᵀ) atTop (𝓝 1) := by
    simpa only [Function.comp_def,(mem_rotations_iff'.mp (h.rotations hB)).1]
      using hL.mul_const Bᵀ
  apply hl.frequently
  apply Eventually.frequently
  refine .of_forall fun j => ⟨h.mul_mem _ (hA _) _ (h.transpose_mem _ hB),?_⟩
  rw [← Matrix.mulVec_mulVec, hi, he]
  constructor
  · intro hh
    have hv' := congrArg (fun w => v ⬝ᵥ w) hh
    simp only [y,dotProduct_smul,dotProduct_add,dotProduct_comm v u,hp,
      smul_eq_mul,zero_add] at hv'
    exact (mul_pos (inv_pos.mpr (hr _)) (mul_pos (hs _) hv)).ne' hv'
  · rw [Submodule.mem_span_pair]
    unfold y
    rw [smul_add,smul_smul]
    exact ⟨_,_,rfl⟩

/-- The orbit of a unit vector has every tangent direction. Approach the
pole along a great circle and factor out the stabilizer before taking a limit. -/
theorem evaluation (u v : V) (hu : u ⬝ᵥ u = 1) (hp : u ⬝ᵥ v = 0) :
    ∃ A ∈ algebra h, A *ᵥ u = v := by
  by_cases hv : v = 0
  · exact ⟨0,Submodule.zero_mem _,by simp [hv]⟩
  let e : M →ₗ[ℝ] V := (Matrix.mulVecBilin ℝ ℝ).flip u
  let K := algebra h ⊓ LinearMap.ker e
  let S := Submodule.span ℝ ({u,v} : Set V)
  obtain ⟨P,hc⟩ := K.exists_isCompl
  obtain ⟨f,g,ht,hf,hg,he⟩ := coordinates hc.symm
  have ha := (approach h u v hu (by
    have hh := (real_inner_self_pos (x := WithLp.toLp 2 v)).mpr (by simpa using hv)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hh
    simpa using hh) hp).and_eventually he
  have hn : ∃ᶠ X in 𝓝 (0 : M), X ∈ P ∧ exp X ∈ G ∧ X ≠ 0 ∧ exp X *ᵥ u ∈ S := by
    apply ht.frequently
    apply ha.mono
    rintro a ⟨⟨hm,hn,hs⟩,heq⟩
    have hi := (hg a).1
    have hj : g a *ᵥ u = 0 := (hg a).2
    rw [← heq, ← Matrix.mulVec_mulVec, fixed hj] at hn hs
    rw [← heq] at hm
    have hx := h.mul_mem _ hm _ (negative h (by simpa using hi (1 : ℝ)))
    rw [Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl (g a)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero, Matrix.mul_one] at hx
    exact ⟨hf a,hx,fun hz => hn (by simp [hz]),hs⟩
  let : FirstCountableTopology M :=
    inferInstanceAs (FirstCountableTopology (Coord n → Coord n → ℝ))
  obtain ⟨X,hX,hm⟩ := exists_seq_forall_of_frequently hn
  obtain ⟨A,hA,hP,hne,φ,_,hl⟩ := extract h hX (fun i => (hm i).1)
    (fun i => (hm i).2.2.1) (fun i => (hm i).2.1)
  have hh : A *ᵥ u ∈ S := by
    apply S.closed_of_finiteDimensional.mem_of_tendsto
      ((e.continuous_of_finiteDimensional.tendsto A).comp hl)
    apply Eventually.of_forall
    intro i
    simp only [Function.comp_apply,map_smul,map_sub]
    apply S.smul_mem
    apply S.sub_mem (hm _).2.2.2
    change (1 : M) *ᵥ u ∈ S
    rw [Matrix.one_mulVec]
    exact Submodule.subset_span (by simp)
  obtain ⟨a,b,heq⟩ := Submodule.mem_span_pair.mp hh
  have ho : u ⬝ᵥ (A *ᵥ u) = 0 := by
    have hr := dotProduct_mulVec_swap A u u
    rw [skew h hA,Matrix.neg_mulVec,dotProduct_neg] at hr
    linarith
  rw [← heq,dotProduct_add] at ho
  have hz : a = 0 := by simpa [dotProduct_smul,hu,hp] using ho
  rw [hz,zero_smul,zero_add] at heq
  have hb : b ≠ 0 := by
    intro hz'
    rw [hz',zero_smul] at heq
    exact hne (Submodule.disjoint_def.mp hc.disjoint _ ⟨hA,heq.symm⟩ hP)
  exact ⟨_, (algebra h).smul_mem b⁻¹ hA, by
    rw [Matrix.smul_mulVec, ← heq, inv_smul_smul₀ hb]⟩

end
end FromAxioms.SphereLie
