import FromAxioms.EvaporationOrder

/-!
# One channel on all reference blocks

Construct a single complex-linear map by taking weak operator limits
wherever they exist. The domain contains every density operator and their
linear span. For each finite reference every input block lies in that same
domain, and the output blocks are obtained by applying the same map. This
also specifies precisely what tensoring this channel with the identity means.
-/

namespace FromAxioms.EvaporationChannel
open Filter EvaporationRecords EvaporationOperators EvaporationDensity EvaporationWeak
open EvaporationOrder
open scoped Topology InnerProductSpace
noncomputable section

variable {H K R ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Fintype R]
    [CompleteSpace H] [CompleteSpace K]
    {α : Type} {J : α → Type} [∀ n, Fintype (J n)]
    (L : Filter α) (S : ∀ n, Emission H K (J n))

/-- The regulated channel without a reference. -/
def reduced {I : Type} [Fintype I] (T : Emission H K I) (ρ : H →L[ℂ] H) :=
  EvaporationDensity.discard (branch T) ρ

private theorem closed {ρ τ : H →L[ℂ] H} {σ υ : K →L[ℂ] K} (a : ℂ)
    (h : Weak L (fun n => reduced (S n) ρ) σ) (g : Weak L (fun n => reduced (S n) τ) υ) :
    Weak L (fun n => reduced (S n) (a • ρ + τ)) (a • σ + υ) := by
  intro x y
  simpa only [reduced, EvaporationDensity.discard, sum_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    inner_add_right, inner_smul_right] using ((h x y).const_mul a).add (g x y)

private theorem zero_limit : Weak L (fun n => reduced (S n) 0) 0 := by
  intro x y
  simp [reduced, EvaporationDensity.discard]
  exact tendsto_const_nhds

def domain : Submodule ℂ (H →L[ℂ] H) where
  carrier := {ρ | ∃ σ, Weak L (fun n => reduced (S n) ρ) σ}
  zero_mem' := ⟨0, zero_limit L S⟩
  add_mem' := by
    rintro ρ τ ⟨σ, h⟩ ⟨υ, g⟩
    exact ⟨σ + υ, by simpa only [one_smul] using closed L S 1 h g⟩
  smul_mem' := by
    rintro c ρ ⟨σ, h⟩
    exact ⟨c • σ, by simpa only [add_zero] using closed L S c h (zero_limit L S)⟩

variable [L.NeBot]

/-- No value outside the domain is needed. -/
def Φ : domain L S →ₗ[ℂ] (K →L[ℂ] K) where
  toFun ρ := Classical.choose ρ.property
  map_add' ρ τ := by
    apply Weak.unique (Classical.choose_spec (ρ + τ).property)
    simpa only [one_smul, Submodule.coe_add] using closed L S 1
      (Classical.choose_spec ρ.property) (Classical.choose_spec τ.property)
  map_smul' c ρ := by
    apply Weak.unique (Classical.choose_spec (c • ρ).property)
    simpa only [add_zero, RingHom.id_apply, Submodule.coe_smul_of_tower] using
      closed L S c (Classical.choose_spec ρ.property) (zero_limit L S)

theorem limit (ρ : domain L S) :
    Weak L (fun n => reduced (S n) ρ.val) (Φ L S ρ) :=
  Classical.choose_spec ρ.property

theorem positive (ρ : domain L S) (hρ : ρ.val.IsPositive) : (Φ L S ρ).IsPositive :=
  (limit L S ρ).positive fun n => discard_positive (branch (S n)) hρ

/-- An arbitrary matrix block in the reference basis. -/
def coordinate (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (i : R) :
    Joint R H →L[ℂ] H :=
  PiLp.proj 2 (fun _ : R => H) i

def block (ρ : Joint R H →L[ℂ] Joint R H) (i j : R) :=
  coordinate H i ∘L ρ ∘L (coordinate H j).adjoint

private theorem natural {I : Type} [Fintype I] (T : Emission H K I)
    (ρ : Joint R H →L[ℂ] Joint R H) (i j : R) :
    block (radiation T ρ) i j = reduced T (block ρ i j) := by
  have hc (B : H →L[ℂ] K) (r : R) :
      coordinate K r ∘L amplify R B = B ∘L coordinate H r :=
    ContinuousLinearMap.ext fun _ => rfl
  have hd (B : H →L[ℂ] K) (r : R) :
      (amplify R B).adjoint ∘L (coordinate K r).adjoint =
        (coordinate H r).adjoint ∘L B.adjoint := by
    simpa only [ContinuousLinearMap.adjoint_comp] using
      congrArg ContinuousLinearMap.adjoint (hc B r)
  apply ContinuousLinearMap.ext
  intro x
  simp only [block, radiation, reduced, EvaporationDensity.discard, sum_apply,
    ContinuousLinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := DFunLike.congr_fun (hd (branch T k) j) x
  simp only [ContinuousLinearMap.comp_apply] at e
  rw [e]
  rfl

variable {L S} {b : HilbertBasis ι ℂ K}
    {ρ : Joint R H →L[ℂ] Joint R H} {σ : Joint R K →L[ℂ] Joint R K}

omit [L.NeBot] in
theorem block_limit (hw : Weak L (fun n => radiation (S n) ρ) σ) (i j : R) :
    Weak L (fun n => reduced (S n) (block ρ i j)) (block σ i j) := by
  intro x y
  simp only [← natural]
  simpa only [block, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left] using
    hw ((coordinate K i).adjoint x) ((coordinate K j).adjoint y)

/-- This is the entrywise action of the single map Φ on ρ, including
the off-diagonal blocks. -/
def TensorIdentity (L : Filter α) [L.NeBot] (S : ∀ n, Emission H K (J n))
    (ρ : Joint R H →L[ℂ] Joint R H) (σ : Joint R K →L[ℂ] Joint R K) : Prop :=
  ∀ i j, ∃ h : block ρ i j ∈ domain L S, Φ L S ⟨block ρ i j, h⟩ = block σ i j

theorem tensor (hw : Weak L (fun n => radiation (S n) ρ) σ) : TensorIdentity L S ρ σ := by
  intro i j
  have h := block_limit hw i j
  refine ⟨⟨_, h⟩, ?_⟩
  exact (limit L S _).unique h

omit [L.NeBot] in
private theorem rebuild (x : Joint R H) :
    (∑ i, (coordinate H i).adjoint (x i)) = x := by
  apply ext_inner_right ℂ
  intro y
  rw [sum_inner, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => ContinuousLinearMap.adjoint_inner_left _ _ _

/-- Blockwise evaluation determines the weak limit without any
positivity or normalization hypothesis on the input. -/
theorem TensorIdentity.weak (h : TensorIdentity L S ρ σ) :
    Weak L (fun n => radiation (S n) ρ) σ := by
  intro x y
  let X (i : R) := (coordinate K i).adjoint (x i)
  let Y (i : R) := (coordinate K i).adjoint (y i)
  have hc (i j : R) :
      Tendsto (fun n => ⟪X i, radiation (S n) ρ (Y j)⟫_ℂ) L (𝓝 ⟪X i, σ (Y j)⟫_ℂ) := by
    obtain ⟨hd, he⟩ := h i j
    have ht := limit L S ⟨block ρ i j, hd⟩ (x i) (y j)
    rw [he] at ht
    change Tendsto (fun n => ⟪x i, reduced (S n) (block ρ i j) (y j)⟫_ℂ) _ _ at ht
    simp only [← natural] at ht
    simpa only [X, Y, block, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left] using ht
  have hx : ∑ i, X i = x := rebuild x
  have hy : ∑ i, Y i = y := rebuild y
  simpa only [← inner_sum, ← map_sum, ← sum_inner, hx, hy] using
    tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => hc i j))

/-- Complete positivity also holds for unnormalized positive inputs
whenever their reference blocks are in the channel's domain. -/
theorem TensorIdentity.positive (h : TensorIdentity L S ρ σ) (hp : ρ.IsPositive) :
    σ.IsPositive :=
  h.weak.positive fun n => completely_positive (S n) hp

/-- Equality on all blocks determines the entire operator. -/
theorem TensorIdentity.unique {τ : Joint R K →L[ℂ] Joint R K}
    (h : TensorIdentity L S ρ σ) (g : TensorIdentity L S ρ τ) : σ = τ := by
  have eq (i j : R) : block σ i j = block τ i j := by
    obtain ⟨_, hi⟩ := h i j
    obtain ⟨_, hj⟩ := g i j
    exact hi.symm.trans hj
  apply ContinuousLinearMap.ext
  intro x
  rw [← rebuild x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext i
  exact DFunLike.congr_fun (eq i j) (x j)

/-- Complete positivity and trace preservation on states, together
with the operational limit. -/
theorem complete (h : Tracked b L S) (hr : State ρ) :
    ∃! σ, State σ ∧ TensorIdentity L S ρ σ ∧ Observed L S ρ σ := by
  obtain ⟨σ, ⟨hs, ho⟩, _⟩ := h.output hr
  have ht := tensor (ho.matrix hr hs)
  exact ⟨σ, ⟨hs, ht, ho⟩, fun _ g => g.2.1.unique ht⟩

theorem observed_iff (h : Tracked b L S) (hr : State ρ) :
    Observed L S ρ σ ∧ State σ ↔ TensorIdentity L S ρ σ := by
  constructor
  · exact fun hh => tensor (hh.1.matrix hr hh.2)
  · intro ht
    obtain ⟨τ, ⟨hs, hu, ho⟩, _⟩ := complete h hr
    rw [ht.unique hu]
    exact ⟨ho, hs⟩

omit [L.NeBot] [CompleteSpace K] in
private theorem singleton_norm (x : Joint Unit K) : ‖coordinate K () x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    Fintype.sum_unique]
  rfl

omit [L.NeBot] in
private theorem singleton_right (x : H) :
    coordinate H () ((coordinate H ()).adjoint x) = x := by
  let q : Joint Unit H := WithLp.toLp 2 (fun _ => x)
  have h := rebuild q
  rw [Fintype.sum_unique] at h
  exact congrArg (coordinate H ()) h

omit [L.NeBot] in
private theorem singleton_adjoint (x : H) : ‖(coordinate H ()).adjoint x‖ = ‖x‖ := by
  rw [← singleton_norm, singleton_right]

theorem state_channel (h : Tracked b L S) {A : H →L[ℂ] H} (ha : State A) :
    ∃ hd : A ∈ domain L S, State (Φ L S ⟨A, hd⟩) := by
  have hi := ha.push (coordinate H ()).adjoint singleton_adjoint
  obtain ⟨τ, ⟨ht, hu, _⟩, _⟩ := complete h hi
  have hb := hu () ()
  have eq : block ((coordinate H ()).adjoint ∘L A ∘L (coordinate H ()).adjoint.adjoint)
      () () = A := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [block, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_adjoint,
      singleton_right]
  rw [eq] at hb
  obtain ⟨hd, hv⟩ := hb
  refine ⟨hd, ?_⟩
  rw [hv]
  exact ht.push (coordinate K ()) singleton_norm

/-- In particular, the single map is defined throughout the complex
span of the positive trace-one operators. -/
theorem contains_states (h : Tracked b L S) :
    Submodule.span ℂ {A : H →L[ℂ] H | State A} ≤ domain L S :=
  Submodule.span_le.mpr fun _ ha => (state_channel h ha).choose

end
end FromAxioms.EvaporationChannel

/-!
## Independence of the reference basis

A finite reference Hilbert space can be represented using any
orthonormal basis. A unitary change of coordinates before the experiment
gives the corresponding change of coordinates on the derived output.
-/

namespace FromAxioms.EvaporationBasis
open Filter EvaporationOperators EvaporationDensity EvaporationChannel EvaporationOrder
open EvaporationWeak EvaporationRecords
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K R T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K] [Fintype R] [Fintype T] [DecidableEq R]

private theorem inclusion (i : R) (v : H) :
    (coordinate H i).adjoint v = PiLp.single 2 i v := by
  apply ext_inner_right ℂ
  intro q
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
    rfl
  · intro j _ hj
    simp [hj]
  · simp

variable (U : EuclideanSpace ℂ R ≃ₗᵢ[ℂ] EuclideanSpace ℂ T)

def entry (i : T) (j : R) := U (EuclideanSpace.single j 1) i

private theorem columns (r s : R) :
    ∑ i, conj (entry U i r) * entry U i s = if r = s then 1 else 0 := by
  calc
    _ = ⟪U (EuclideanSpace.single r 1), U (EuclideanSpace.single s 1)⟫_ℂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.inner_apply]
      exact mul_comm _ _
    _ = _ := by
      rw [U.inner_map_map, EuclideanSpace.inner_single_right]
      by_cases h : r = s
      · subst s
        simp
      · simp [h, Ne.symm h]

def rebase (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Joint R H →L[ℂ] Joint T H :=
  ∑ i, (coordinate H i).adjoint ∘L (∑ j, entry U i j • coordinate H j)

theorem apply_change (x : Joint R H) (i : T) :
    rebase U H x i = ∑ j, entry U i j • x j := by
  classical
  simp only [rebase, sum_apply, ContinuousLinearMap.comp_apply, inclusion, WithLp.ofLp_sum,
    Finset.sum_apply, smul_apply]
  rw [Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
    rfl
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem inner_change (x y : Joint R H) :
    ⟪rebase U H x, rebase U H y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [apply_change, sum_inner]
  simp only [inner_sum, inner_smul_left]
  simp only [inner_smul_right, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, columns]

theorem norm_change (x : Joint R H) : ‖rebase U H x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans
    ((congrArg Complex.re (inner_change U x x)).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _))

theorem commute (B : H →L[ℂ] K) :
    amplify T B ∘L rebase U H = rebase U K ∘L amplify R B := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  simp only [ContinuousLinearMap.comp_apply, amplify_apply, apply_change, map_sum, map_smul]

def switched (ρ : Joint R H →L[ℂ] Joint R H) : Joint T H →L[ℂ] Joint T H :=
  rebase U H ∘L ρ ∘L (rebase U H).adjoint

theorem natural {J : Type} [Fintype J] (S : Emission H K J) (ρ : Joint R H →L[ℂ] Joint R H) :
    radiation S (switched U ρ) = switched U (radiation S ρ) := by
  have hd (B : H →L[ℂ] K) :
      (rebase U H).adjoint ∘L (amplify T B).adjoint =
        (amplify R B).adjoint ∘L (rebase U K).adjoint := by
    simpa only [ContinuousLinearMap.adjoint_comp] using
      congrArg ContinuousLinearMap.adjoint (commute U B)
  apply ContinuousLinearMap.ext
  intro x
  simp only [radiation, switched, EvaporationDensity.discard, sum_apply,
    ContinuousLinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := DFunLike.congr_fun (hd (branch S i)) x
  simp only [ContinuousLinearMap.comp_apply] at he
  rw [he]
  exact DFunLike.congr_fun (commute U (branch S i)) _

variable {ι α : Type} {b : HilbertBasis ι ℂ K} {J : α → Type}
    [∀ n, Fintype (J n)] {S : ∀ n, Emission H K (J n)}
    {L : Filter α} [L.NeBot] {ρ : Joint R H →L[ℂ] Joint R H} {σ : Joint R K →L[ℂ] Joint R K}

theorem independent (h : Tracked b L S) (hr : State ρ) (ht : TensorIdentity L S ρ σ) :
    State (switched U ρ) ∧ State (switched U σ) ∧
      TensorIdentity L S (switched U ρ) (switched U σ) := by
  obtain ⟨ho, hs⟩ := (observed_iff h hr).mpr ht
  refine ⟨hr.push _ (norm_change U), hs.push _ (norm_change U), tensor ?_⟩
  intro x y
  simp only [natural]
  simp only [switched, ContinuousLinearMap.comp_apply]
  simpa only [ContinuousLinearMap.adjoint_inner_left] using
    ho.matrix hr hs ((rebase U K).adjoint x) ((rebase U K).adjoint y)

theorem any_basis {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : OrthonormalBasis R ℂ E) (e : OrthonormalBasis T ℂ E)
    (h : Tracked b L S) (hr : State ρ) (ht : TensorIdentity L S ρ σ) :
    let U := d.repr.symm.trans e.repr
    State (switched U ρ) ∧ State (switched U σ) ∧
      TensorIdentity L S (switched U ρ) (switched U σ) :=
  independent _ h hr ht

end
end FromAxioms.EvaporationBasis

/-!
## Trace preservation on the complex span of states

Every element is a finite complex linear combination of positive
trace-one operators, which may have infinite rank. We prove that the
channel preserves the trace, including on non-self-adjoint elements,
with the input and output traces computed in arbitrary bases.
-/

namespace FromAxioms.EvaporationChannel
open Filter EvaporationRecords EvaporationDensity EvaporationOperators EvaporationOrder
open scoped InnerProductSpace
noncomputable section

variable {H K R ι κ ν : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Fintype R]
    [CompleteSpace H] [CompleteSpace K]
    {α : Type} {J : α → Type} [∀ n, Fintype (J n)] {L : Filter α} [L.NeBot]
    {S : ∀ n, Emission H K (J n)} {b : HilbertBasis ι ℂ K}

def traceClass (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Submodule.span ℂ {A : H →L[ℂ] H | State A}

theorem state_sum {ρ : H →L[ℂ] H} (h : State ρ) (v : HilbertBasis κ ℂ H) :
    HasSum (fun i => ⟪v i, ρ (v i)⟫_ℂ) 1 := by
  have hs := Complex.hasSum_ofReal.mpr (h.trace v)
  rw [Complex.ofReal_one] at hs
  have he (i : κ) : ((⟪v i, ρ (v i)⟫_ℂ).re : ℂ) = ⟪v i, ρ (v i)⟫_ℂ := by
    have hsymm : ⟪ρ (v i), v i⟫_ℂ = ⟪v i, ρ (v i)⟫_ℂ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h.1.isSelfAdjoint _ _
    rw [← hsymm]
    exact ((ContinuousLinearMap.isPositive_iff_complex _).mp h.1 _).1
  simpa only [he] using hs

def action (h : Tracked b L S) : traceClass H →ₗ[ℂ] (K →L[ℂ] K) :=
  (Φ L S).comp (Submodule.inclusion (contains_states h))

theorem action_state (h : Tracked b L S) {ρ : traceClass H} (hp : State ρ.val) :
    State (action h ρ) :=
  (state_channel h hp).choose_spec

private theorem preserve (F : traceClass H →ₗ[ℂ] (K →L[ℂ] K))
    (hF : ∀ ρ : traceClass H, State ρ.val → State (F ρ)) (u : HilbertBasis κ ℂ H)
    (v : HilbertBasis ν ℂ K) (ρ : traceClass H) :
    F ρ ∈ traceClass K ∧ ∃ t : ℂ,
      HasSum (fun i => ⟪u i, ρ.val (u i)⟫_ℂ) t ∧
      HasSum (fun j => ⟪v j, F ρ (v j)⟫_ℂ) t := by
  obtain ⟨ρ,hρ⟩ := ρ
  refine Submodule.span_induction (p := fun A ha =>
    F ⟨A,ha⟩ ∈ traceClass K ∧ ∃ t : ℂ,
      HasSum (fun i => ⟪u i, A (u i)⟫_ℂ) t ∧
      HasSum (fun j => ⟪v j, F ⟨A,ha⟩ (v j)⟫_ℂ) t) ?_ ?_ ?_ ?_ hρ
  · intro A ha
    have hb := hF ⟨A, Submodule.subset_span ha⟩ ha
    exact ⟨Submodule.subset_span hb, 1, state_sum ha u, state_sum hb v⟩
  · change F 0 ∈ traceClass K ∧ ∃ t : ℂ, _ ∧
      HasSum (fun j => ⟪v j, F 0 (v j)⟫_ℂ) t
    rw [map_zero]
    exact ⟨(traceClass K).zero_mem, 0, by simp, by simp⟩
  · rintro A B ha hb ⟨hx, a, ha₁, ha₂⟩ ⟨hy, b', hb₁, hb₂⟩
    let x : traceClass H := ⟨A,ha⟩
    let y : traceClass H := ⟨B,hb⟩
    change F (x + y) ∈ traceClass K ∧ ∃ t : ℂ, _ ∧
      HasSum (fun j => ⟪v j, F (x + y) (v j)⟫_ℂ) t
    rw [map_add]
    refine ⟨(traceClass K).add_mem hx hy, a + b', ?_, ?_⟩
    · simpa only [add_apply, inner_add_right] using ha₁.add hb₁
    · simpa only [x, y, add_apply, inner_add_right] using ha₂.add hb₂
  · rintro c A ha ⟨hx, a, ha₁, ha₂⟩
    let x : traceClass H := ⟨A,ha⟩
    change F (c • x) ∈ traceClass K ∧ ∃ t : ℂ, _ ∧
      HasSum (fun j => ⟪v j, F (c • x) (v j)⟫_ℂ) t
    rw [map_smul]
    refine ⟨(traceClass K).smul_mem c hx, c * a, ?_, ?_⟩
    · simpa only [smul_apply, inner_smul_right] using ha₁.mul_left c
    · simpa only [x, smul_apply, inner_smul_right] using ha₂.mul_left c

theorem trace_preserved (h : Tracked b L S) (u : HilbertBasis κ ℂ H)
    (v : HilbertBasis ν ℂ K) (ρ : traceClass H) :
    action h ρ ∈ traceClass K ∧ ∃ t : ℂ,
      HasSum (fun i => ⟪u i, ρ.val (u i)⟫_ℂ) t ∧
      HasSum (fun j => ⟪v j, action h ρ (v j)⟫_ℂ) t :=
  preserve (action h) (fun _ => action_state h) u v ρ

def restricted (h : Tracked b L S) : traceClass H →ₗ[ℂ] traceClass K :=
  (action h).codRestrict (traceClass K) (fun ρ => by
    obtain ⟨_, u, _⟩ := exists_hilbertBasis ℂ H
    exact (trace_preserved h u b ρ).1)

section Modes
open EvaporationTests EvaporationEndpoint InnerProductSpace
open scoped ComplexConjugate Topology

private theorem projector (ψ : H) : rankOne ℂ ψ ψ ∈ traceClass H := by
  by_cases hz : ψ = 0
  · rw [rankOne_eq_zero.mpr (Or.inl hz)]
    exact (traceClass H).zero_mem
  let c := (‖ψ‖ : ℂ)⁻¹
  have hu : ‖c • ψ‖ = 1 := by simp [c, norm_smul, hz]
  have he : rankOne ℂ (c • ψ) (c • ψ) = (c * conj c) • rankOne ℂ ψ ψ := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    simp only [inner_right_rankOne_apply, inner_smul_right, inner_smul_left, smul_apply]
    ring
  have hs : rankOne ℂ (c • ψ) (c • ψ) ∈ traceClass H :=
    Submodule.subset_span (pure_state _ hu)
  rw [he] at hs
  have hc : c * conj c ≠ 0 := by simp [c,hz]
  simpa only [inv_smul_smul₀ hc] using (traceClass H).smul_mem (c * conj c)⁻¹ hs

/-- Polarization puts each off-diagonal matrix unit in the same domain
as the density operators. -/
theorem matrix_unit (ψ χ : H) : rankOne ℂ ψ χ ∈ traceClass H := by
  let Q (v : H) := rankOne ℂ v v
  have he : (4 : ℂ) • rankOne ℂ ψ χ =
      (Q (ψ + χ) - Q (ψ - χ)) +
      Complex.I • (Q (ψ + Complex.I • χ) - Q (ψ - Complex.I • χ)) := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    simp only [Q, smul_apply, add_apply, sub_apply, inner_add_right, inner_sub_right,
      inner_smul_right, inner_right_rankOne_apply, inner_add_left, inner_sub_left,
      inner_smul_left, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hs : (4 : ℂ) • rankOne ℂ ψ χ ∈ traceClass H := by
    rw [he]
    exact (traceClass H).add_mem ((traceClass H).sub_mem (projector _) (projector _))
      ((traceClass H).smul_mem _ ((traceClass H).sub_mem (projector _) (projector _)))
  simpa only [inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0)] using
    (traceClass H).smul_mem (4 : ℂ)⁻¹ hs

private theorem entry {I : Type} [Fintype I] (T : Emission H K I) (ψ χ : H) (x y : K) :
    ⟪x,reduced T (rankOne ℂ ψ χ) y⟫_ℂ = T.radiation ψ χ x y := by
  rw [← T.gram]
  simp only [reduced, EvaporationDensity.discard, sum_apply, ContinuousLinearMap.comp_apply,
    inner_sum, rankOne_apply, map_smul, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    branch_apply, PiLp.inner_apply, RCLike.inner_apply, Emission.slice_apply, inner_conj_symm,
    mul_comm]

theorem action_entry (h : Tracked b L S) (ψ χ : H) (x y : K) :
    ⟪x, action h ⟨rankOne ℂ ψ χ, matrix_unit ψ χ⟩ y⟫_ℂ = kernel L S ψ χ x y := by
  have ht := limit L S ⟨rankOne ℂ ψ χ,contains_states h (matrix_unit ψ χ)⟩ x y
  change Tendsto (fun n => ⟪x,reduced (S n) (rankOne ℂ ψ χ) y⟫_ℂ) L _ at ht
  simp only [entry] at ht
  exact tendsto_nhds_unique ht (matrix S h.matrix_cauchy ψ χ x y)

/-- Tightness in one complete output basis guarantees tightness in
every complete output basis. No energy cutoff on that basis is used. -/
theorem any_modes (h : Tracked b L S) (d : HilbertBasis κ ℂ K) : Tracked d L S := by
  refine ⟨h.matrix_cauchy,h.remnant_cauchy,(trace_windows d (matrix S h.matrix_cauchy)).mp ?_⟩
  intro ψ χ
  obtain ⟨_,u,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨t,hi,ho⟩ := (trace_preserved h u d ⟨rankOne ℂ ψ χ,matrix_unit ψ χ⟩).2
  have hx : HasSum (fun i => ⟪u i,rankOne ℂ ψ χ (u i)⟫_ℂ) ⟪χ,ψ⟫_ℂ := by
    simpa only [rankOne_apply, inner_smul_right] using u.hasSum_inner_mul_inner χ ψ
  rw [hi.unique hx] at ho
  simpa only [action_entry] using ho

end Modes

section Amplification

variable {ρ τ : Joint R H →L[ℂ] Joint R H} {σ υ : Joint R K →L[ℂ] Joint R K}

private theorem zero_tensor :
    TensorIdentity L S (0 : Joint R H →L[ℂ] Joint R H) 0 := by
  apply tensor
  intro x y
  simp [radiation, EvaporationDensity.discard]

theorem TensorIdentity.linear (h : TensorIdentity L S ρ σ) (g : TensorIdentity L S τ υ) (c : ℂ) :
    TensorIdentity L S (c • ρ + τ) (c • σ + υ) := by
  apply tensor
  intro x y
  simpa only [radiation_linear, add_apply, smul_apply, inner_add_right, inner_smul_right] using
    ((h.weak x y).const_mul c).add (g.weak x y)

theorem TensorIdentity.add (h : TensorIdentity L S ρ σ) (g : TensorIdentity L S τ υ) :
    TensorIdentity L S (ρ + τ) (σ + υ) := by
  simpa only [one_smul] using h.linear g 1

theorem TensorIdentity.smul (h : TensorIdentity L S ρ σ) (c : ℂ) :
    TensorIdentity L S (c • ρ) (c • σ) := by
  simpa only [add_zero] using h.linear zero_tensor c

private theorem lift_exists (h : Tracked b L S) (hp : ρ ∈ traceClass (Joint R H)) :
    ∃ σ, TensorIdentity L S ρ σ := by
  refine Submodule.span_induction (p := fun A _ => ∃ B, TensorIdentity L S A B)
    ?_ ?_ ?_ ?_ hp
  · intro A ha
    obtain ⟨B, ⟨_,ht,_⟩, _⟩ := complete h (ρ := A) ha
    exact ⟨B,ht⟩
  · exact ⟨0,zero_tensor⟩
  · rintro _ _ _ _ ⟨_,hf⟩ ⟨_,hg⟩
    exact ⟨_,hf.add hg⟩
  · rintro c _ _ ⟨_,hf⟩
    exact ⟨_,hf.smul c⟩

/-- A linear operator on the entire span of joint states, not just
the positive unit-trace slice. -/
def amplified (R : Type) [Fintype R] (h : Tracked b L S) :
    traceClass (Joint R H) →ₗ[ℂ] (Joint R K →L[ℂ] Joint R K) where
  toFun ρ := (lift_exists h ρ.property).choose
  map_add' ρ τ := (lift_exists h (ρ + τ).property).choose_spec.unique
    ((lift_exists h ρ.property).choose_spec.add (lift_exists h τ.property).choose_spec)
  map_smul' c ρ := (lift_exists h (c • ρ).property).choose_spec.unique
    ((lift_exists h ρ.property).choose_spec.smul c)

theorem amplified_blocks (h : Tracked b L S) (ρ : traceClass (Joint R H)) :
    TensorIdentity L S ρ.val (amplified R h ρ) :=
  (lift_exists h ρ.property).choose_spec

theorem amplified_positive (h : Tracked b L S) (ρ : traceClass (Joint R H))
    (hp : ρ.val.IsPositive) : (amplified R h ρ).IsPositive :=
  (amplified_blocks h ρ).positive hp

theorem amplified_trace (h : Tracked b L S) (u : HilbertBasis κ ℂ (Joint R H))
    (v : HilbertBasis ν ℂ (Joint R K)) (ρ : traceClass (Joint R H)) :
    amplified R h ρ ∈ traceClass (Joint R K) ∧ ∃ t : ℂ,
      HasSum (fun i => ⟪u i, ρ.val (u i)⟫_ℂ) t ∧
      HasSum (fun j => ⟪v j, amplified R h ρ (v j)⟫_ℂ) t := by
  refine preserve (amplified R h) ?_ u v ρ
  intro τ ht
  exact ((observed_iff h ht).mpr (amplified_blocks h τ)).2

end Amplification

end
end FromAxioms.EvaporationChannel
