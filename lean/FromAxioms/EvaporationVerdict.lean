import FromAxioms.EvaporationChannel

/-!
# Exact positive and negative tests

A positive answer requires one isometry on the full input space. A
negative answer for a tracked theory has a witness whose discrepancy
stays bounded away from zero in the specified limiting procedure.
-/

namespace FromAxioms.EvaporationVerdict
open Filter EvaporationEndpoint EvaporationRecords EvaporationTests EvaporationOrder
open EvaporationDensity EvaporationOperators EvaporationChannel EvaporationScattering
open scoped Topology InnerProductSpace
noncomputable section

variable {H K ι α : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    {J : α → Type} [∀ n, Fintype (J n)]
    (L : Filter α) [L.NeBot] (S : ∀ n, Emission H K (J n))
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (W : ℝ → K ≃ₗᵢ[ℂ] K)

/-- The conclusion in terms of the derived map Φ on every block. -/
def Returns : Prop :=
  (∀ ψ, ‖ψ‖ = 1 → remnant L S ψ = 0) ∧
  ∃ V : H →ₗᵢ[ℂ] K, (∀ t ψ, V (U t ψ) = W t (V ψ)) ∧
    ∀ (R : Type) [Fintype R] (ρ : Joint R H →L[ℂ] Joint R H),
      State ρ → TensorIdentity L S ρ (conjugation V ρ)

def Apart {E : Type} [MetricSpace E] (f g : α → E) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in L, δ ≤ dist (f n) (g n)

/-- The three tests concern a localized remnant, failure of coherent
factorization, and failure of one-sided energy transport, respectively. -/
def Obstruction : Prop :=
  (∃ ψ, ‖ψ‖ = 1 ∧ Apart L (fun n => (S n).remnant ψ) (fun _ => 0)) ∨
  (∃ ψ χ x y a z, Apart L
    (fun n => (S n).radiation ψ χ x y * (S n).radiation a a z z)
    (fun n => (S n).radiation ψ a x z * (S n).radiation a χ z y)) ∨
  (∃ t ψ χ x y, Apart L (fun n => (S n).radiation (U t ψ) χ (W t x) y)
    (fun n => (S n).radiation ψ χ x y))

variable {L S} {b : HilbertBasis ι ℂ K}

theorem apart_iff {E : Type} [MetricSpace E] {f g : α → E} {x y : E}
    (hf : Tendsto f L (𝓝 x)) (hg : Tendsto g L (𝓝 y)) :
    Apart L f g ↔ x ≠ y := by
  constructor
  · rintro ⟨δ, hd, he⟩ rfl
    have hl := ge_of_tendsto (hf.dist hg) he
    rw [dist_self] at hl
    exact hd.not_ge hl
  · intro he
    have hp := dist_pos.mpr he
    exact ⟨_, half_pos hp, ((hf.dist hg).eventually (lt_mem_nhds (half_lt_self hp))).mono
      fun _ hh => le_of_lt hh⟩

theorem returns_iff (h : Tracked b L S) : Returns L S U W ↔ Recovers L S U W := by
  have hn : (∀ ψ, ‖ψ‖ = 1 → remnant L S ψ = 0) ↔ NoRemnant L S := by
    constructor
    · intro h' ψ hp
      rw [← h' ψ hp]
      exact h.remnant_limit ψ hp
    · exact fun h' ψ hp => tendsto_nhds_unique (h.remnant_limit ψ hp) (h' ψ hp)
  rw [Returns, Recovers, hn]
  refine and_congr_right fun _ => exists_congr fun V => and_congr_right fun _ => ?_
  constructor
  · exact fun g R _ ρ hr => ((observed_iff h hr).mpr (g R ρ hr)).1
  · exact fun g R _ ρ hr => (observed_iff h hr).mp ⟨g R ρ hr, ideal_state V hr⟩

variable [Nontrivial H]

theorem tests (h : Tracked b L S) (a : H) (ha : a ≠ 0) :
    Returns L S U W ↔ NoRemnant L S ∧ QubitWindows L S b a ∧ PhaseTest L S U W := by
  rw [returns_iff U W h, recovery_tests b U W L S a ha, and_iff_right h.matrix_cauchy]

theorem endpoint (h : Tracked b L S) :
    Returns L S U W ↔ Scatters U W (remnant L S) (kernel L S) :=
  (returns_iff U W h).trans (h.endpoint U W)

theorem obstruction (h : Tracked b L S) :
    ¬ Returns L S U W ↔ Obstruction L S U W := by
  have hf := matrix S h.matrix_cauchy
  have hc := channel_of_limit _ hf (.of_forall fun n => (S n).radiation_channel)
    (fun ψ χ y => ⟨‖ψ‖ * (‖χ‖ * ‖y‖), .of_forall fun n x => (S n).radiation_bound ψ χ x y⟩)
  rw [endpoint U W h, criterion b U W _ _ hc, and_iff_right h.trace]
  simp only [Minors, Energy, not_and_or, not_forall, exists_prop, Obstruction]
  refine or_congr (exists_congr fun ψ => and_congr_right fun hψ => ?_) (or_congr ?_ ?_)
  · exact (apart_iff (h.remnant_limit ψ hψ) tendsto_const_nhds).symm
  · refine exists_congr fun ψ => exists_congr fun χ => exists_congr fun x =>
      exists_congr fun y => exists_congr fun a => exists_congr fun z => ?_
    exact (apart_iff ((hf ψ χ x y).mul (hf a a z z)) ((hf ψ a x z).mul (hf a χ z y))).symm
  · refine exists_congr fun t => exists_congr fun ψ => exists_congr fun χ =>
      exists_congr fun x => exists_congr fun y => ?_
    exact (apart_iff (hf (U t ψ) χ (W t x) y) (hf ψ χ x y)).symm

end
end FromAxioms.EvaporationVerdict

/-!
## Comparing a cutoff prescription with finite-time continuum observations

Finite-time predictions in the continuum serve as the reference. The
cutoff-first prescription agrees by construction. Other prescriptions
must control the discrepancy along the samples they actually use.
-/

namespace FromAxioms.EvaporationOrder
open Filter EvaporationEndpoint EvaporationRecords EvaporationTests EvaporationVerdict
open EvaporationChannel EvaporationOperators EvaporationDensity
open scoped Topology InnerProductSpace
noncomputable section

section Scalar

variable {E : Type} [NormedAddCommGroup E] (p : Procedure) (f : Sample → E)

def atTime (t : ℝ) := (atTop : Filter ℕ).limUnder (fun n => f (n,t))

def Consistent : Prop :=
  Tendsto (fun z => f z - atTime f z.2) p.tail (𝓝 0)

private theorem pullback {g : ℝ → E} {a : E}
    (h : Tendsto (fun z => g z.2) p.tail (𝓝 a)) : Tendsto g atTop (𝓝 a) := by
  have e : Tendsto (fun z : Sample => g z.2) Procedure.cutoffFirst.tail (𝓝 a) ↔
      Tendsto g atTop (𝓝 a) :=
    cutoff_then_time (f := fun z => g z.2) (fun _ _ => tendsto_const_nhds)
  cases p
  · exact e.mp h
  · rw [Metric.tendsto_nhds] at h ⊢
    intro ε hε
    obtain ⟨_, hn⟩ := (eventually_curry_iff.mp (h ε hε)).exists
    exact hn
  · exact e.mp (Procedure.cutoffFirst.of_joint h)

theorem consistent_first (hi : ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun n => f (n,t)) atTop (𝓝 (atTime f t))) :
    Consistent Procedure.cutoffFirst f := by
  refine (cutoff_then_time (f := fun z => f z - atTime f z.2) (g := fun _ => 0) ?_).mpr tendsto_const_nhds
  intro t ht
  simpa only [sub_self] using (hi t ht).sub (tendsto_const_nhds (x := atTime f t))

theorem consistent_iff {a : E} (hi : ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun n => f (n,t)) atTop (𝓝 (atTime f t))) (h : Tendsto f p.tail (𝓝 a)) :
    Consistent p f ↔ Tendsto f Procedure.cutoffFirst.tail (𝓝 a) := by
  rw [cutoff_then_time (f := f) (g := atTime f) hi]
  constructor
  · intro hs
    unfold Consistent at hs
    refine pullback (g := atTime f) p ?_
    simpa only [sub_sub_cancel, sub_zero] using h.sub hs
  · intro ht
    unfold Consistent
    simpa only [Function.comp_def, sub_self] using h.sub (ht.comp p.late)

end Scalar

variable {H K ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {J : ℕ → Type} [∀ n, Fintype (J n)]
    {b : HilbertBasis ι ℂ K} {p : Procedure} {S : ∀ z : Sample, Emission H K (J z.1)}

structure Certified (b : HilbertBasis ι ℂ K) (p : Procedure)
    (S : ∀ z : Sample, Emission H K (J z.1)) : Prop where
  continuum : FirstStage (I := J) b Procedure.cutoffFirst S
  inner : FirstStage (I := J) b p S
  final : Tracked b p.tail S
  amplitudes : ∀ ψ χ x y, Consistent p (fun z => (S z).radiation ψ χ x y)
  flags : ∀ ψ, ‖ψ‖ = 1 → Consistent p (fun z => (S z).remnant ψ)

theorem certify_first (hi : FirstStage (I := J) b Procedure.cutoffFirst S)
    (ho : Tracked b Procedure.cutoffFirst.tail S) : Certified (J := J) b Procedure.cutoffFirst S := by
  refine ⟨hi, hi, ho, fun ψ χ x y => consistent_first _ (fun t ht => ?_),
    fun ψ hψ => consistent_first _ (fun t ht => ?_)⟩
  · exact matrix _ (hi t ht).matrix_cauchy ψ χ x y
  · exact (hi t ht).remnant_limit ψ hψ

theorem certify_joint (hi : FirstStage (I := J) b Procedure.cutoffFirst S)
    (ho : Tracked b Procedure.joint.tail S) : Certified (J := J) b Procedure.joint S := by
  refine ⟨hi, ho, ho, fun ψ χ x y => ?_, fun ψ hψ => ?_⟩
  · have h := matrix S ho.matrix_cauchy ψ χ x y
    exact (consistent_iff Procedure.joint (fun z => (S z).radiation ψ χ x y)
      (fun t ht => matrix (fun n => S (n,t)) (hi t ht).matrix_cauchy ψ χ x y) h).mpr
      (Procedure.cutoffFirst.of_joint h)
  · have h := ho.remnant_limit ψ hψ
    exact (consistent_iff Procedure.joint (fun z => (S z).remnant ψ)
      (fun t ht => (hi t ht).remnant_limit ψ hψ) h).mpr
      (Procedure.cutoffFirst.of_joint h)

theorem Certified.matrix_first (h : Certified (J := J) b p S) :
    MatrixLimit Procedure.cutoffFirst.tail (fun z => (S z).radiation) (kernel p.tail S) := by
  intro ψ χ x y
  exact (consistent_iff p (fun z => (S z).radiation ψ χ x y)
    (fun t ht => matrix (fun n => S (n,t)) (h.continuum t ht).matrix_cauchy ψ χ x y)
    (matrix S h.final.matrix_cauchy ψ χ x y)).mp (h.amplitudes ψ χ x y)

theorem Certified.remnant_first (h : Certified (J := J) b p S) (ψ : H) (hψ : ‖ψ‖ = 1) :
    Tendsto (fun z => (S z).remnant ψ) Procedure.cutoffFirst.tail (𝓝 (remnant p.tail S ψ)) :=
  (consistent_iff p (fun z => (S z).remnant ψ)
    (fun t ht => (h.continuum t ht).remnant_limit ψ hψ)
    (h.final.remnant_limit ψ hψ)).mp (h.flags ψ hψ)

theorem Certified.tracked_first (h : Certified (J := J) b p S) :
    Tracked b Procedure.cutoffFirst.tail S :=
  ⟨fun ψ χ x y => (h.matrix_first ψ χ x y).cauchy_map,
   fun ψ hψ => (h.remnant_first ψ hψ).cauchy_map, (trace_windows b h.matrix_first).mp h.final.trace⟩

theorem Certified.order_independent [CompleteSpace H] [CompleteSpace K] [Nontrivial H]
    (h : Certified (J := J) b p S) (U : ℝ → H ≃ₗᵢ[ℂ] H) (W : ℝ → K ≃ₗᵢ[ℂ] K) :
    Returns p.tail S U W ↔ Returns Procedure.cutoffFirst.tail S U W := by
  rw [endpoint U W h.final, returns_iff U W h.tracked_first]
  exact (recovers_iff_endpoint U W h.matrix_first h.remnant_first).symm

variable {κ : Type} {d : HilbertBasis κ ℂ K} {q : Procedure}

/-- Different complete output bases or certified prescriptions cannot
alter the radiation kernel. -/
theorem Certified.same (h : Certified (J := J) b p S) (g : Certified (J := J) d q S) :
    kernel p.tail S = kernel q.tail S := by
  funext ψ χ x y
  exact tendsto_nhds_unique (h.matrix_first ψ χ x y) (g.matrix_first ψ χ x y)

theorem Certified.same_output [CompleteSpace H] [CompleteSpace K]
    (h : Certified (J := J) b p S) (g : Certified (J := J) d q S)
    {R : Type} [Fintype R] {ρ : Joint R H →L[ℂ] Joint R H}
    {σ τ : Joint R K →L[ℂ] Joint R K} (hr : State ρ)
    (hp : TensorIdentity p.tail S ρ σ) (hq : TensorIdentity q.tail S ρ τ) : σ = τ := by
  obtain ⟨_,v,he,hv⟩ := hr.decompose
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have ht := h.final.elements he hv.summable x y
  rw [h.same g] at ht
  exact (tendsto_nhds_unique (hp.weak x y) ht).trans
    (tendsto_nhds_unique (g.final.elements he hv.summable x y) (hq.weak x y))

/-- No independent choice of phase in each energy sector is allowed.
The entire freedom in an isometric realization is one global phase. -/
theorem Certified.phase [Nontrivial H] (h : Certified (J := J) b p S)
    (g : Certified (J := J) d q S) {V W : H →ₗᵢ[ℂ] K}
    (hv : ∀ ψ χ x y, kernel p.tail S ψ χ x y = ⟪x,V ψ⟫_ℂ * ⟪V χ,y⟫_ℂ)
    (hw : ∀ ψ χ x y, kernel q.tail S ψ χ x y = ⟪x,W ψ⟫_ℂ * ⟪W χ,y⟫_ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ, W ψ = c • V ψ := by
  obtain ⟨a',ha'⟩ := exists_ne (0 : H)
  let a := (‖a'‖ : ℂ)⁻¹ • a'
  have ha : ‖a‖ = 1 := by simp [a, norm_smul, ha']
  have hs : ⟪W a,W a⟫_ℂ = 1 := by
    rw [W.inner_map_map, inner_self_eq_norm_sq_to_K, ha, RCLike.ofReal_one, one_pow]
  let c := ⟪V a,W a⟫_ℂ
  have he (ψ : H) : W ψ = c • V ψ := by
    apply ext_inner_left ℂ
    intro x
    have ht := hw ψ a x (W a)
    rw [← h.same g, hv, hs, mul_one] at ht
    rw [inner_smul_right, mul_comm]
    exact ht.symm
  refine ⟨c,?_,he⟩
  have ht := congrArg norm (he a)
  rw [norm_smul, V.norm_map, W.norm_map, ha, mul_one] at ht
  exact ht.symm

theorem Certified.any_modes [CompleteSpace H] [CompleteSpace K]
    (h : Certified (J := J) b p S) (v : HilbertBasis κ ℂ K) :
    Certified (J := J) v p S := by
  refine ⟨fun t ht => EvaporationChannel.any_modes (h.continuum t ht) v,
    ?_, EvaporationChannel.any_modes h.final v, h.amplitudes, h.flags⟩
  cases p with
  | cutoffFirst => exact fun t ht => EvaporationChannel.any_modes (h.continuum t ht) v
  | lateFirst => exact fun n => EvaporationChannel.any_modes (h.inner n) v
  | joint => exact EvaporationChannel.any_modes h.final v

end
end FromAxioms.EvaporationOrder

/-!
## A fixed experiment witnessing a loss of coherence

One failing reference-qubit input gives a positive shortfall which
persists for all sufficiently late samples and every radiation window
at once. The window can even depend on the sample. The key quantity
is the square of the trace of the compression minus its purity. It
increases as the window grows, since every summand is a Gram determinant.
-/

namespace FromAxioms.EvaporationDeficit
open Filter EvaporationEndpoint EvaporationRecords EvaporationRecords.Purity
open EvaporationOrder EvaporationTests EvaporationVerdict
open scoped Topology InnerProductSpace
noncomputable section

variable {H K ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (b : HilbertBasis ι ℂ K) (F : H → H → K → K → ℂ)

def deficit (ψ a : H) (s : Finset ι) :=
  (weight b F ψ s + weight b F a s) ^ 2 - qubitPurity b F ψ a s

private theorem double_mono {f : ι → ι → ℝ} (h : ∀ i j, 0 ≤ f i j) {s t : Finset ι}
    (hs : s ⊆ t) : ∑ i ∈ s, ∑ j ∈ s, f i j ≤ ∑ i ∈ t, ∑ j ∈ t, f i j := by
  refine le_trans (b := ∑ i ∈ s, ∑ j ∈ t, f i j) (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => h i j)) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => Finset.sum_nonneg fun j _ => h i j)

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
private theorem purity_mono (ψ a : H) {s t : Finset ι} (hs : s ⊆ t) :
    qubitPurity b F ψ a s ≤ qubitPurity b F ψ a t := by
  have hm (x y : H) : blockSquare b F x y s ≤ blockSquare b F x y t :=
    double_mono (f := fun i j => ‖F x y (b i) (b j)‖ ^ 2) (fun _ _ => sq_nonneg _) hs
  exact add_le_add (add_le_add (add_le_add (hm ψ ψ) (hm ψ a)) (hm a ψ)) (hm a a)

variable {I : Type} [Fintype I] (T : Emission H K I)

private theorem gram (ψ χ : H) (x y : K) :
    0 ≤ (T.radiation ψ ψ x x).re * (T.radiation χ χ y y).re - ‖T.radiation ψ χ x y‖ ^ 2 := by
  rw [← T.gram, ← T.gram, ← T.gram]
  have hd (v : Hidden I) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hd, hd, mul_comm, ← mul_pow]
  exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_inner_le_norm _ _))

theorem monotone (ψ a : H) {s t : Finset ι} (hs : s ⊆ t) :
    deficit b T.radiation ψ a s ≤ deficit b T.radiation ψ a t := by
  have hm (x y : H) :
      weight b T.radiation x s * weight b T.radiation y s - blockSquare b T.radiation x y s ≤
      weight b T.radiation x t * weight b T.radiation y t - blockSquare b T.radiation x y t := by
    unfold weight blockSquare
    simp only [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    exact double_mono (fun i j => gram T x y (b i) (b j)) hs
  unfold deficit qubitPurity
  linarith only [hm ψ ψ, hm ψ a, hm a ψ, hm a a]

private theorem bounds (ψ : H) (s : Finset ι) :
    weight b T.radiation ψ s ∈ Set.Icc (0 : ℝ) (‖ψ‖ ^ 2) := by
  have he (i : ι) : (T.radiation ψ ψ (b i) (b i)).re =
      ∑ j, ‖⟪b i,T.op j ψ⟫_ℂ‖ ^ 2 := by
    rw [← T.gram]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).trans (EuclideanSpace.norm_sq_eq _)
  simp_rw [weight, he]
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [Finset.sum_comm, ← T.sum_norm ψ]
    exact Finset.sum_le_sum fun _ _ => b.orthonormal.sum_inner_products_le _

theorem controls (ψ a : H) (s t : Finset ι) :
    deficit b T.radiation ψ a s ≤
      (‖ψ‖ ^ 2 + ‖a‖ ^ 2) ^ 2 - qubitPurity b T.radiation ψ a t := by
  classical
  have hs : s ⊆ s ∪ t := Finset.subset_union_left
  refine (monotone b T ψ a hs).trans ?_
  have hp := bounds b T ψ (s ∪ t)
  have ha := bounds b T a (s ∪ t)
  exact sub_le_sub ((sq_le_sq₀ (add_nonneg hp.1 ha.1) (by positivity)).mpr (add_le_add hp.2 ha.2))
    (purity_mono b T.radiation ψ a Finset.subset_union_right)

variable {α : Type} {J : α → Type} [∀ n, Fintype (J n)] (L : Filter α)
    (S : ∀ n, Emission H K (J n))

def Shortfall (a : H) : Prop :=
  ∃ ψ : H, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in L, ∀ s : Finset ι,
    δ ≤ (‖ψ‖ ^ 2 + ‖a‖ ^ 2) ^ 2 - qubitPurity b (S n).radiation ψ a s

variable {b L S} [L.NeBot]

private theorem window (h : Tracked b L S) (ψ a : H) (s : Finset ι) :
    Tendsto (fun n => deficit b (S n).radiation ψ a s) L
      (𝓝 (deficit b (kernel L S) ψ a s)) := by
  have hf := matrix S h.matrix_cauchy
  have hw (x : H) : Tendsto (fun n => weight b (S n).radiation x s) L
      (𝓝 (weight b (kernel L S) x s)) :=
    tendsto_finsetSum s fun i _ => (Complex.continuous_re.tendsto _).comp (hf x x (b i) (b i))
  exact (((hw ψ).add (hw a)).pow 2).sub (purity_window_limit b hf a ψ s)

theorem shortfall_iff (h : Tracked b L S) (a : H) :
    Shortfall b L S a ↔ ¬ QubitWindows L S b a := by
  constructor
  · rintro ⟨ψ,δ,hd,he⟩ hp
    obtain ⟨s,hs⟩ := (hp ψ δ hd).exists
    obtain ⟨n,hn,hg⟩ := (he.and hs).exists
    rw [Real.dist_eq, abs_sub_comm] at hg
    exact (hn s).not_gt ((le_abs_self _).trans_lt hg)
  · intro hn
    have hex : ∃ ψ s, 0 < deficit b (kernel L S) ψ a s := by
      by_contra! hle
      apply hn
      apply (qubit_iff b (matrix S h.matrix_cauchy) a).mpr
      intro ψ
      have hw (x : H) : Tendsto (weight b (kernel L S) x) atTop (𝓝 (‖x‖ ^ 2)) := by
        have ht := (Complex.continuous_re.tendsto _).comp
          (show Tendsto (fun s : Finset ι => ∑ i ∈ s, kernel L S x x (b i) (b i))
            atTop (𝓝 ⟪x,x⟫_ℂ) from h.trace x x)
        have hd : (⟪x,x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
        simp only [Function.comp_def, Complex.re_sum, hd] at ht
        exact ht
      refine (((hw ψ).add (hw a)).pow 2).congr' (.of_forall fun s => ?_)
      have hge : 0 ≤ deficit b (kernel L S) ψ a s := by
        apply ge_of_tendsto (window h ψ a s)
        filter_upwards with n
        have hmono := monotone b (S n) ψ a (Finset.empty_subset s)
        simpa [deficit, weight, qubitPurity, blockSquare] using hmono
      exact sub_eq_zero.mp (le_antisymm (hle ψ s) hge)
    obtain ⟨ψ,s,hp⟩ := hex
    refine ⟨ψ,_,half_pos hp,?_⟩
    filter_upwards [(window h ψ a s).eventually_const_lt (half_lt_self hp)] with n hn
    exact fun t => hn.le.trans (controls b (S n) ψ a s t)

variable [CompleteSpace H] [CompleteSpace K] [Nontrivial H]

/-- When the flag and clock tests pass, this is the entire remaining
obstruction, for any nonzero choice of anchor. -/
theorem witness (U : ℝ → H ≃ₗᵢ[ℂ] H) (W : ℝ → K ≃ₗᵢ[ℂ] K) (h : Tracked b L S)
    (hr : NoRemnant L S) (ht : PhaseTest L S U W) {a : H} (ha : a ≠ 0) :
    ¬ Returns L S U W ↔ Shortfall b L S a := by
  rw [tests U W h a ha, and_iff_right hr, and_iff_left ht, shortfall_iff h a]

end
end FromAxioms.EvaporationDeficit
