import FromAxioms.EvaporationTests
import Mathlib.Order.Filter.Curry
import FromAxioms.EvaporationDensity

/-!
# Late time and removal of the regulator

A sample consists of a resolution n and retarded time t. In an iterated
limit we check the inner limits separately. The order is fixed before
testing any input, mode, remnant flag or observable. We also permit the
stronger independent joint limit.
-/

namespace FromAxioms.EvaporationOrder
open Filter EvaporationEndpoint EvaporationRecords EvaporationTests
open scoped Topology InnerProductSpace
noncomputable section

abbrev Sample := ℕ × ℝ

inductive Procedure
  | cutoffFirst
  | lateFirst
  | joint

def Procedure.tail : Procedure → Filter Sample
  | .cutoffFirst => map Prod.swap ((atTop : Filter ℝ).curry (atTop : Filter ℕ))
  | .lateFirst => (atTop : Filter ℕ).curry (atTop : Filter ℝ)
  | .joint => (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)

private theorem curry_neBot {α β : Type} (l : Filter α) (m : Filter β) [l.NeBot] [m.NeBot] :
    (l.curry m).NeBot := by
  constructor
  intro h
  have he := eventually_false_iff_eq_bot.mpr h
  rw [eventually_curry_iff] at he
  obtain ⟨_, hm⟩ := he.exists
  exact hm.exists.choose_spec

instance (p : Procedure) : p.tail.NeBot := by
  cases p
  · exact (curry_neBot _ _).map Prod.swap
  · exact curry_neBot _ _
  · unfold Procedure.tail
    infer_instance

theorem Procedure.le_joint (p : Procedure) : p.tail ≤ Procedure.joint.tail := by
  cases p
  · exact tendsto_prod_swap.mono_left curry_le_prod
  · exact curry_le_prod
  · exact le_rfl

theorem Procedure.resolution (p : Procedure) :
    Tendsto Prod.fst p.tail (atTop : Filter ℕ) :=
  tendsto_fst.mono_left p.le_joint

theorem Procedure.late (p : Procedure) :
    Tendsto Prod.snd p.tail (atTop : Filter ℝ) :=
  tendsto_snd.mono_left p.le_joint

/-- If the joint limit exists, both iterated filters have that same limit. -/
theorem Procedure.of_joint (p : Procedure) {X : Type} [TopologicalSpace X] {f : Sample → X}
    {z : X} (h : Tendsto f Procedure.joint.tail (𝓝 z)) : Tendsto f p.tail (𝓝 z) :=
  h.mono_left p.le_joint

section Iterated
variable {α β X : Type} [MetricSpace X] {l : Filter α} {m : Filter β} [m.NeBot]

/-- The curried filter alone does not assert existence of inner limits. -/
theorem iterated {f : α × β → X} {g : α → X} {z : X}
    (hi : ∀ᶠ a in l, Tendsto (fun b => f (a,b)) m (𝓝 (g a))) :
    Tendsto f (l.curry m) (𝓝 z) ↔ Tendsto g l (𝓝 z) := by
  rw [Metric.tendsto_nhds, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    filter_upwards [hi, eventually_curry_iff.mp (h (ε / 2) (half_pos hε))] with a ha he
    exact lt_of_le_of_lt (le_of_tendsto (ha.dist tendsto_const_nhds)
      (he.mono fun _ hh => hh.le)) (half_lt_self hε)
  · intro h ε hε
    rw [eventually_curry_iff]
    filter_upwards [hi, h ε hε] with a ha he
    exact (ha.dist tendsto_const_nhds).eventually (gt_mem_nhds he)

theorem cutoff_then_time {f : Sample → X} {g : ℝ → X} {z : X}
    (hi : ∀ t, 0 ≤ t → Tendsto (fun n => f (n,t)) atTop (𝓝 (g t))) :
    Tendsto f Procedure.cutoffFirst.tail (𝓝 z) ↔ Tendsto g atTop (𝓝 z) := by
  rw [Procedure.tail, tendsto_map'_iff]
  exact iterated ((eventually_ge_atTop 0).mono fun t ht => hi t ht)

theorem time_then_cutoff {f : Sample → X} {g : ℕ → X} {z : X}
    (hi : ∀ n, Tendsto (fun t => f (n,t)) atTop (𝓝 (g n))) :
    Tendsto f Procedure.lateFirst.tail (𝓝 z) ↔ Tendsto g atTop (𝓝 z) :=
  iterated (.of_forall hi)

end Iterated

variable {H K ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {α : Type} {J : α → Type} [∀ n, Fintype (J n)]

/-- Data needed at a nontrivial limit stage. TraceWindows explicitly
requires that the outgoing basis captures probability in the limit. -/
structure Tracked (b : HilbertBasis ι ℂ K) (L : Filter α)
    (S : ∀ n, Emission H K (J n)) : Prop where
  matrix_cauchy : KernelCauchy L S
  remnant_cauchy : ∀ ψ, ‖ψ‖ = 1 → Cauchy (map (fun n => (S n).remnant ψ) L)
  tight : TraceWindows b L (fun n => (S n).radiation)

def remnant (L : Filter α) (S : ∀ n, Emission H K (J n)) (ψ : H) :=
  L.limUnder (fun n => (S n).remnant ψ)

variable {b : HilbertBasis ι ℂ K} {L : Filter α} [L.NeBot]
    {S : ∀ n, Emission H K (J n)}

theorem Tracked.remnant_limit (h : Tracked b L S) (ψ : H) (hψ : ‖ψ‖ = 1) :
    Tendsto (fun n => (S n).remnant ψ) L (𝓝 (remnant L S ψ)) :=
  tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (h.remnant_cauchy ψ hψ))

theorem Tracked.probability (h : Tracked b L S) (ψ : H) (hψ : ‖ψ‖ = 1) :
    remnant L S ψ ∈ Set.Icc (0 : ℝ) 1 := by
  have ht := h.remnant_limit ψ hψ
  constructor
  · apply ge_of_tendsto ht
    exact .of_forall fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · apply le_of_tendsto ht
    filter_upwards with n
    refine ((S n).remnant_le ψ).trans ?_
    have he := (S n).balance ψ
    rw [hψ, one_pow] at he
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) he.le

theorem Tracked.trace (h : Tracked b L S) : CompleteTrace b (kernel L S) :=
  (trace_windows b (matrix S h.matrix_cauchy)).mpr h.tight

theorem Tracked.unique (h : Tracked b L S) {Φ : H → H → K → K → ℂ}
    (hf : MatrixLimit L (fun n => (S n).radiation) Φ) :
    Φ = kernel L S := by
  funext ψ χ x y
  exact tendsto_nhds_unique (hf ψ χ x y) (matrix S h.matrix_cauchy ψ χ x y)

theorem Tracked.endpoint [CompleteSpace H] [CompleteSpace K] [Nontrivial H]
    (h : Tracked b L S) (U : ℝ → H ≃ₗᵢ[ℂ] H) (W : ℝ → K ≃ₗᵢ[ℂ] K) :
    Recovers L S U W ↔ Scatters U W (remnant L S) (kernel L S) :=
  recovers_iff_endpoint U W (matrix S h.matrix_cauchy) h.remnant_limit

theorem track_of_recovery [CompleteSpace H] [CompleteSpace K] [Nontrivial H]
    (b : HilbertBasis ι ℂ K) {U : ℝ → H ≃ₗᵢ[ℂ] H} {W : ℝ → K ≃ₗᵢ[ℂ] K}
    (h : Recovers L S U W) : Tracked b L S := by
  obtain ⟨a, ha⟩ := exists_ne (0 : H)
  obtain ⟨hc, hr, hp, _⟩ := (recovery_tests b U W L S a ha).mp h
  exact ⟨hc, fun ψ hψ => (hr ψ hψ).cauchy_map, trace_of_qubit b hc hp⟩

variable {I : ℕ → Type} [∀ n, Fintype (I n)]

/-- For iterated limits, track the outgoing trace and all remnant
probabilities at the first stage, before taking the outer limit. -/
def FirstStage (b : HilbertBasis ι ℂ K) (p : Procedure)
    (S : ∀ z : Sample, Emission H K (I z.1)) : Prop :=
  match p with
  | .cutoffFirst => ∀ t : ℝ, 0 ≤ t →
      Tracked b atTop (fun n : ℕ => S (n,t))
  | .lateFirst => ∀ n : ℕ, Tracked b atTop (fun t : ℝ => S (n,t))
  | .joint => Tracked b Procedure.joint.tail S

end
end FromAxioms.EvaporationOrder

/-!
## Deriving the output state without assuming recovery

The same limit defines a unique observed output state on the original
asymptotic region and the reference even if a remnant persists or the
limiting channel has more than one Kraus operator.
-/

namespace FromAxioms.EvaporationOrder
open Filter EvaporationEndpoint EvaporationRecords EvaporationTests
open EvaporationDensity EvaporationOperators EvaporationWeak
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K R ι κ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Fintype R]
    {α : Type} {J : α → Type} [∀ n, Fintype (J n)] {L : Filter α} [L.NeBot]
    {b : HilbertBasis ι ℂ K} {S : ∀ n, Emission H K (J n)}

section Basis
variable [DecidableEq R]

private theorem block_inner (i : R) (x : K) (q : Joint R K) :
    ⟪PiLp.single 2 i x, q⟫_ℂ = ⟪x, q i⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [InnerProductSpace ℂ K] in
private theorem block_sum (x : Joint R K) :
    (∑ i, PiLp.single 2 i (x i) : Joint R K) = x := by
  ext j
  simp [WithLp.ofLp_sum, Finset.sum_apply]

private theorem block_basis [CompleteSpace K] (b : HilbertBasis ι ℂ K) :
    ∃ B : HilbertBasis (R × ι) ℂ (Joint R K),
      ∀ r i, B (r,i) = PiLp.single 2 r (b i) := by
  classical
  let f (a : R × ι) : Joint R K := PiLp.single 2 a.1 (b a.2)
  have hf : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    rintro ⟨r,i⟩ ⟨s,j⟩
    simp only [f, block_inner, PiLp.single_apply]
    by_cases h : r = s
    · subst s
      simp [orthonormal_iff_ite.mp b.orthonormal]
    · simp [h]
  have hd : (Submodule.span ℂ (Set.range f))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    ext r
    change x r = 0
    have he (j : ι) : ⟪b j, x r⟫_ℂ = 0 := by
      rw [← block_inner]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (f := f) (r,j))) hx
    apply norm_eq_zero.mp
    have hp := (EvaporationDensity.parseval b (x r)).tsum_eq
    simp only [he, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, tsum_zero] at hp
    exact sq_eq_zero_iff.mp hp.symm
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hf hd, fun r i => by simp [f]⟩

end Basis

variable [CompleteSpace H] [CompleteSpace K]
    {ρ : Joint R H →L[ℂ] Joint R H} {σ : Joint R K →L[ℂ] Joint R K}

set_option maxHeartbeats 500000 in
/-- The limit on an arbitrary positive trace-one input can be computed
from the same kernel using any of its square-summable ensembles. -/
theorem Tracked.block [DecidableEq R] (h : Tracked b L S) {q : κ → Joint R H}
    (he : Expansion ρ q) (hp : Summable fun a => ‖q a‖ ^ 2)
    (r s : R) (x y : K) :
    Tendsto (fun n => ⟪PiLp.single 2 r x, radiation (S n) ρ (PiLp.single 2 s y)⟫_ℂ) L
      (𝓝 (∑' a, kernel L S (q a r) (q a s) x y)) := by
  let f (n : α) (a : κ) := (S n).radiation (q a r) (q a s) x y
  have bound (n : α) (a : κ) : ‖f n a‖ ≤ ‖x‖ * ‖y‖ * ‖q a‖ ^ 2 := by
    refine ((S n).radiation_bound _ _ _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (PiLp.norm_apply_le (q a) r)
      (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (q a) s) (norm_nonneg y))
      (by positivity) (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
    ring
  have ht := tendsto_tsum_of_dominated_convergence (f := f)
    (hp.mul_left (‖x‖ * ‖y‖)) (fun a => matrix S h.matrix_cauchy (q a r) (q a s) x y)
    (.of_forall bound)
  refine ht.congr' (.of_forall fun n => ?_)
  apply HasSum.tsum_eq
  let X : Joint R K := PiLp.single 2 r x
  let Y : Joint R K := PiLp.single 2 s y
  have hl (a : κ) : f n a =
      ⟪X, radiation (S n) (InnerProductSpace.rankOne ℂ (q a) (q a)) Y⟫_ℂ :=
    (pure_block (S n) (q a) r s x y).symm
  change HasSum (f n) ⟪X, radiation (S n) ρ Y⟫_ℂ
  rw [funext hl]
  simp only [radiation, EvaporationDensity.discard, sum_apply, inner_sum]
  apply hasSum_sum
  intro i _
  let A := amplify R (branch (S n) i)
  convert! (he.conjugate A X Y) using 1
  funext a
  simp only [A, ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right, X, Y, mul_comm]

theorem Tracked.elements (h : Tracked b L S) {q : κ → Joint R H}
    (he : Expansion ρ q) (hp : Summable fun a => ‖q a‖ ^ 2) (x y : Joint R K) :
    Tendsto (fun n => ⟪x, radiation (S n) ρ y⟫_ℂ) L
      (𝓝 (∑ r, ∑ s, ∑' a, kernel L S (q a r) (q a s) (x r) (y s))) := by
  classical
  have ht := tendsto_finsetSum Finset.univ (fun r _ =>
    tendsto_finsetSum Finset.univ (fun s _ => h.block he hp r s (x r) (y s)))
  refine ht.congr' (.of_forall fun n => ?_)
  simp only [← inner_sum, ← map_sum, ← sum_inner, block_sum]

theorem Tracked.weak (h : Tracked b L S) (hr : State ρ) :
    ∃ σ, Weak L (fun n => radiation (S n) ρ) σ ∧ σ.IsPositive := by
  obtain ⟨κ, q, he, hp⟩ := hr.decompose
  apply weak_limit (fun n => channel_state (S n) hr)
  exact fun x y => ⟨_,h.elements he hp.summable x y⟩

private theorem rows {f : κ → ι → ℝ} {g : κ → ℝ} {t : ℝ}
    (hn : ∀ a i, 0 ≤ f a i) (ha : ∀ a, HasSum (f a) (g a)) (hg : HasSum g t) :
    HasSum (fun i => ∑' a, f a i) t := by
  have hs : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun p => hn p.1 p.2)).mpr ⟨fun a => (ha a).summable, ?_⟩
    simp only [(ha _).tsum_eq]
    exact hg.summable
  have hx := hs.tsum_comm
  have ht := hs.prod_symm.prod
  change Summable (fun i => ∑' a, f a i) at ht
  simp only [(ha _).tsum_eq, hg.tsum_eq] at hx
  exact ht.hasSum_iff.mpr hx

private theorem joint_sum {f : R × ι → ℝ} {g : R → ℝ} {t : ℝ}
    (hn : ∀ p, 0 ≤ f p) (hr : ∀ r, HasSum (fun i => f (r,i)) (g r))
    (hg : ∑ r, g r = t) : HasSum f t := by
  have hs := (summable_prod_of_nonneg hn).mpr
    ⟨fun r => (hr r).summable, (hasSum_fintype _).summable⟩
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod, tsum_fintype]
  simp only [(hr _).tsum_eq, hg]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem Tracked.weights (h : Tracked b L S) (v : H) :
    HasSum (fun i => (kernel L S v v (b i) (b i)).re) (‖v‖ ^ 2) := by
  have he := (h.trace v v).map Complex.reCLM Complex.continuous_re
  change HasSum _ (⟪v,v⟫_ℂ).re at he
  rw [show (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) v] at he
  exact he

omit [CompleteSpace H] [CompleteSpace K] in
private theorem Tracked.nonneg (h : Tracked b L S) (v : H) (x : K) :
    0 ≤ (kernel L S v v x x).re :=
  ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (matrix S h.matrix_cauchy v v x x))
    (.of_forall fun n => (S n).radiation_channel.positive v x)

/-- Tightness on the unamplified pure inputs suffices for trace
preservation on every joint state of arbitrary rank. -/
theorem Tracked.state (h : Tracked b L S) (hr : State ρ)
    (hw : Weak L (fun n => radiation (S n) ρ) σ) : State σ := by
  classical
  obtain ⟨κ, q, he, hp⟩ := hr.decompose
  obtain ⟨B, hb⟩ := block_basis (R := R) b
  have ht (r : R) (i : ι) : (⟪B (r,i), σ (B (r,i))⟫_ℂ).re =
      ∑' a, (kernel L S (q a r) (q a r) (b i) (b i)).re := by
    have hs : Summable fun a => kernel L S (q a r) (q a r) (b i) (b i) := by
      apply hp.summable.of_norm_bounded
      intro a
      refine le_of_tendsto (matrix S h.matrix_cauchy _ _ _ _).norm
        (.of_forall fun n => ((S n).radiation_bound _ _ _ _).trans ?_)
      rw [b.orthonormal.1, mul_one, mul_one, ← sq]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le (q a) r)
    rw [hb, tendsto_nhds_unique (hw _ _) (h.block he hp.summable r r (b i) (b i)),
      Complex.re_tsum hs]
  refine ⟨hw.positive fun n => completely_positive (S n) hr.1, R × ι, B, ?_⟩
  refine joint_sum (g := fun r => ∑' a, ‖q a r‖ ^ 2) ?_ ?_ ?_
  · rintro ⟨r,i⟩
    rw [ht]
    exact tsum_nonneg fun a => h.nonneg _ _
  · intro r
    have hrq : Summable fun a => ‖q a r‖ ^ 2 :=
      hp.summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun a => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le (q a) r))
    simp only [ht]
    exact rows (fun a i => h.nonneg (q a r) (b i)) (fun a => h.weights (q a r)) hrq.hasSum
  · rw [← Summable.tsum_finsetSum (f := fun r a => ‖q a r‖ ^ 2) (fun r _ =>
      hp.summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun a => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le (q a) r)))]
    simp only [← PiLp.norm_sq_eq_of_L2, hp.tsum_eq]

/-- No purity, no energy condition and no vanishing-remnant hypothesis. -/
theorem Tracked.output (h : Tracked b L S) (hr : State ρ) :
    ∃! σ, State σ ∧ Observed L S ρ σ := by
  obtain ⟨σ, hw, _⟩ := h.weak hr
  have hs := h.state hr hw
  have ho : Observed L S ρ σ := fun _ B C _ ε hε =>
    hw.uniform B (fun n => channel_state (S n) hr) hs C ε hε
  exact ⟨σ, ⟨hs, ho⟩, fun _ ht => ht.2.unique ho hr ht.1 hs⟩

end
end FromAxioms.EvaporationOrder
