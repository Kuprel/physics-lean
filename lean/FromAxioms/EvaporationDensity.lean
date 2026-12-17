import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Positive trace-one operators on arbitrary complex Hilbert spaces

Trace is first tested in just one Hilbert basis. We derive the ensemble
description from the positive square root, then prove basis independence
and compute expectations of bounded observables. The ensemble index need
not be fixed in advance. No separability assumption is needed.
-/

namespace FromAxioms.EvaporationDensity
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {ι κ : Type}

/-- The weak expansion of ρ as a sum of outer products. -/
def Expansion (ρ : E →L[ℂ] E) (p : ι → E) : Prop :=
  ∀ x y, HasSum (fun i => ⟪x, p i⟫_ℂ * ⟪p i, y⟫_ℂ) ⟪x, ρ y⟫_ℂ

/-- For a positive operator finite trace is the trace-class condition. -/
def State (ρ : E →L[ℂ] E) : Prop :=
  ρ.IsPositive ∧ ∃ (κ : Type) (b : HilbertBasis κ ℂ E),
    HasSum (fun j => (⟪b j, ρ (b j)⟫_ℂ).re) 1

/-- The product Aρ is tested against a complete orthonormal basis. -/
def expectation (b : HilbertBasis κ ℂ E) (ρ A : E →L[ℂ] E) :=
  ∑' j, ⟪b j, A (ρ (b j))⟫_ℂ

variable {ρ : E →L[ℂ] E} {p : ι → E}

theorem parseval (b : HilbertBasis κ ℂ E) (x : E) :
    HasSum (fun j => ‖⟪b j, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  apply Complex.hasSum_ofReal.mp
  have h := b.hasSum_inner_mul_inner x x
  rw [inner_self_eq_norm_sq_to_K] at h
  rw [Complex.ofReal_pow]
  convert! h using 1
  funext j
  rw [← inner_conj_symm x (b j), mul_comm, Complex.mul_conj, Complex.sq_norm]

theorem Expansion.diagonal (h : Expansion ρ p) (x : E) :
    HasSum (fun i => ‖⟪x, p i⟫_ℂ‖ ^ 2) (⟪x, ρ x⟫_ℂ).re := by
  have t := (h x x).map Complex.reCLM Complex.continuous_re
  convert! t using 1
  funext i
  change _ = (⟪x, p i⟫_ℂ * ⟪p i, x⟫_ℂ).re
  rw [← inner_conj_symm (p i) x, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem Expansion.conjugate [CompleteSpace E] [CompleteSpace F] (h : Expansion ρ p)
    (A : E →L[ℂ] F) : Expansion (A ∘L ρ ∘L A.adjoint) (fun i => A (p i)) := by
  intro x y
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right] using h (A.adjoint x) (A.adjoint y)

theorem pure_expansion (v : E) :
    Expansion (InnerProductSpace.rankOne ℂ v v) (fun _ : Unit => v) := by
  intro x y
  rw [InnerProductSpace.rankOne_apply, inner_smul_right]
  simp [mul_comm]

variable [CompleteSpace E]

/-- No ensemble is part of the definition of State. Take columns of the
positive square root in the basis used for the trace. -/
theorem State.decompose (h : State ρ) :
    ∃ (ι : Type) (p : ι → E), Expansion ρ p ∧ HasSum (fun i => ‖p i‖ ^ 2) 1 := by
  obtain ⟨hp, κ, b, ht⟩ := h
  obtain ⟨A, hA, _, hsq⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hp.isSelfAdjoint hp.spectrumRestricts
  have symm : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  have pair (x y : E) : ⟪A x, A y⟫_ℂ = ⟪x, ρ y⟫_ℂ := by
    rw [symm, ← hsq]
    rfl
  refine ⟨κ, fun i => A (b i), ?_, ?_⟩
  · intro x y
    have hh := b.hasSum_inner_mul_inner (A x) (A y)
    rw [pair] at hh
    convert! hh using 1
    funext i
    rw [symm (b i), symm x]
  · convert! ht using 1
    funext i
    rw [← pair]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

omit [CompleteSpace E] in
private theorem square_sum (b : HilbertBasis κ ℂ E) (p : ι → E)
    (hp : Summable fun i => ‖p i‖ ^ 2) :
    Summable (Function.uncurry fun i j => ‖⟪b j, p i⟫_ℂ‖ ^ 2) := by
  refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun i =>
    (parseval b (p i)).summable, ?_⟩
  simp only [(parseval b _).tsum_eq]
  exact hp

omit [CompleteSpace E] in
/-- Changing the output basis does not change the trace. -/
theorem Expansion.trace (h : Expansion ρ p) {t : ℝ}
    (hp : HasSum (fun i => ‖p i‖ ^ 2) t) (b : HilbertBasis κ ℂ E) :
    HasSum (fun j => (⟪b j, ρ (b j)⟫_ℂ).re) t := by
  have hs := square_sum b p hp.summable
  have he := hs.tsum_comm
  have hh := hs.prod_symm.prod
  change Summable (fun j => ∑' i, ‖⟪b j, p i⟫_ℂ‖ ^ 2) at hh
  simp only [(h.diagonal _).tsum_eq, (parseval b _).tsum_eq, hp.tsum_eq] at he hh
  exact hh.hasSum_iff.mpr he

theorem State.trace (h : State ρ) (b : HilbertBasis κ ℂ E) :
    HasSum (fun j => (⟪b j, ρ (b j)⟫_ℂ).re) 1 := by
  obtain ⟨_, _, he, hp⟩ := h.decompose
  exact he.trace hp b

theorem state_of_expansion (pos : ρ.IsPositive) (h : Expansion ρ p)
    (hp : HasSum (fun i => ‖p i‖ ^ 2) 1) : State ρ := by
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis ℂ E
  exact ⟨pos, κ, b, h.trace hp b⟩

theorem pure_state (v : E) (hv : ‖v‖ = 1) : State (InnerProductSpace.rankOne ℂ v v) := by
  apply state_of_expansion (InnerProductSpace.isPositive_rankOne_self _) (pure_expansion v)
  simp [hv]

omit [CompleteSpace E] in
theorem summable_images (hp : Summable fun i => ‖p i‖ ^ 2) (A : E →L[ℂ] F) :
    Summable (fun i => ‖A (p i)‖ ^ 2) := by
  apply (hp.mul_left (‖A‖ ^ 2)).of_nonneg_of_le (fun i => sq_nonneg _)
  intro i
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (A.le_opNorm _)

/-- Absolute convergence justifies both trace operations, even for a
bounded observable which is neither positive nor self-adjoint. -/
theorem Expansion.expect (h : Expansion ρ p) (hp : Summable fun i => ‖p i‖ ^ 2)
    (b : HilbertBasis κ ℂ E) (A : E →L[ℂ] E) :
    HasSum (fun j => ⟪b j, A (ρ (b j))⟫_ℂ) (∑' i, ⟪p i, A (p i)⟫_ℂ) := by
  let f (i : ι) (j : κ) := ⟪b j, A (p i)⟫_ℂ * ⟪p i, b j⟫_ℂ
  have hs : Summable (Function.uncurry f) := by
    apply ((square_sum b (fun i => A (p i)) (summable_images hp A)).add
      (square_sum b p hp)).of_norm_bounded
    rintro ⟨i, j⟩
    simp only [Function.uncurry, f, norm_mul, ← inner_conj_symm (p i) (b j),
      Complex.norm_conj]
    nlinarith [sq_nonneg (‖⟪b j, A (p i)⟫_ℂ‖ - ‖⟪b j, p i⟫_ℂ‖)]
  have row (i : ι) : (∑' j, f i j) = ⟪p i, A (p i)⟫_ℂ := by
    rw [← b.tsum_inner_mul_inner]
    exact tsum_congr fun j => mul_comm _ _
  have col (j : κ) : (∑' i, f i j) = ⟪b j, A (ρ (b j))⟫_ℂ := by
    simpa only [f, ContinuousLinearMap.adjoint_inner_left] using (h (A.adjoint (b j)) (b j)).tsum_eq
  have he := hs.tsum_comm
  have ht := hs.prod_symm.prod
  change Summable (fun j => ∑' i, f i j) at ht
  simp only [row, col] at he ht
  exact ht.hasSum_iff.mpr he

theorem Expansion.expectation_eq (h : Expansion ρ p) (hp : Summable fun i => ‖p i‖ ^ 2)
    (b : HilbertBasis κ ℂ E) (A : E →L[ℂ] E) :
    expectation b ρ A = ∑' i, ⟪p i, A (p i)⟫_ℂ :=
  (h.expect hp b A).tsum_eq

theorem State.expectation_independent (h : State ρ) (b : HilbertBasis κ ℂ E)
    (c : HilbertBasis ι ℂ E) (A : E →L[ℂ] E) :
    expectation b ρ A = expectation c ρ A := by
  obtain ⟨_, _, he, hp⟩ := h.decompose
  rw [he.expectation_eq hp.summable, he.expectation_eq hp.summable]

variable [CompleteSpace F] {J : Type} [Fintype J]

/-- Sum over orthogonal inaccessible outcomes. -/
def discard (A : J → E →L[ℂ] F) (ρ : E →L[ℂ] E) : F →L[ℂ] F :=
  ∑ j, A j ∘L ρ ∘L (A j).adjoint

theorem discard_positive (A : J → E →L[ℂ] F) (h : ρ.IsPositive) :
    (discard A ρ).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ fun j _ => h.conj_adjoint (A j)

theorem discard_state (A : J → E →L[ℂ] F) (ha : ∀ x, ∑ j, ‖A j x‖ ^ 2 = ‖x‖ ^ 2)
    (h : State ρ) : State (discard A ρ) := by
  obtain ⟨_, p, he, hp⟩ := h.decompose
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis ℂ F
  have hi (j : J) := summable_images hp.summable (A j)
  have ht : (∑ j, ∑' i, ‖A j (p i)‖ ^ 2) = 1 := by
    rw [← Summable.tsum_finsetSum (f := fun j i => ‖A j (p i)‖ ^ 2)
      (fun j _ => hi j)]
    simp only [ha, hp.tsum_eq]
  refine ⟨discard_positive A h.1, κ, b, ?_⟩
  rw [← ht]
  simp only [discard, sum_apply, inner_sum, Complex.re_sum]
  exact hasSum_sum fun j _ => (he.conjugate (A j)).trace (hi j).hasSum b

theorem Expansion.discard_expectation (he : Expansion ρ p)
    (hp : Summable fun i => ‖p i‖ ^ 2)
    (A : J → E →L[ℂ] F) (b : HilbertBasis κ ℂ F) (B : F →L[ℂ] F) :
    expectation b (discard A ρ) B = ∑' i, ∑ j, ⟪A j (p i), B (A j (p i))⟫_ℂ := by
  have hi (j : J) := summable_images hp (A j)
  have hj (j : J) : Summable (fun i => ⟪A j (p i), B (A j (p i))⟫_ℂ) := by
    apply ((hi j).mul_left ‖B‖).of_norm_bounded
    intro i
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)).trans_eq ?_
    ring
  rw [Summable.tsum_finsetSum (f := fun j i => ⟪A j (p i), B (A j (p i))⟫_ℂ)
    (fun j _ => hj j)]
  unfold expectation
  apply HasSum.tsum_eq
  simp only [discard, sum_apply, map_sum, inner_sum]
  exact hasSum_sum fun j _ => (he.conjugate (A j)).expect (hi j) b B

theorem State.push (h : State ρ) (A : E →L[ℂ] F) (ha : ∀ x, ‖A x‖ = ‖x‖) :
    State (A ∘L ρ ∘L A.adjoint) := by
  obtain ⟨_, p, he, hp⟩ := h.decompose
  apply state_of_expansion (h.1.conj_adjoint A) (he.conjugate A)
  simpa only [ha] using hp

end
end FromAxioms.EvaporationDensity

/-!
## Weak limits of quantum states

Matrix elements give a positive bounded operator. The additional
requirement of full trace is essential. Once the limit is a state, the
convergence is uniform on each bounded ball of observables.
-/

namespace FromAxioms.EvaporationWeak
open Filter EvaporationDensity
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {E ι κ α : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {L : Filter α} {T : α → E →L[ℂ] E}
    {ρ σ : E →L[ℂ] E}

/-- Convergence of all matrix elements of the state. -/
def Weak (L : Filter α) (T : α → E →L[ℂ] E) (ρ : E →L[ℂ] E) : Prop :=
  ∀ x y, Tendsto (fun n => ⟪x, T n y⟫_ℂ) L (𝓝 ⟪x, ρ y⟫_ℂ)

theorem matrix_bound (h : State ρ) (x y : E) : ‖⟪x, ρ y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
  obtain ⟨_, p, he, hp⟩ := h.decompose
  have hg := hp.mul_left (‖x‖ * ‖y‖)
  rw [mul_one] at hg
  apply (he x y).norm_le_of_bounded hg
  intro i
  rw [norm_mul]
  refine (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  ring

omit [CompleteSpace E] in
theorem Weak.unique [L.NeBot] (h : Weak L T ρ) (h' : Weak L T σ) : ρ = σ := by
  exact ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x =>
    tendsto_nhds_unique (h x y) (h' x y)

omit [CompleteSpace E] in
theorem Weak.positive [L.NeBot] (h : Weak L T ρ) (hp : ∀ n, (T n).IsPositive) :
    ρ.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have ht : Tendsto (fun n => ⟪T n x, x⟫_ℂ) L (𝓝 ⟪ρ x, x⟫_ℂ) := by
    simpa only [Function.comp_def, inner_conj_symm] using
      (Complex.continuous_conj.tendsto _).comp (h x x)
  have hn (n : α) := (ContinuousLinearMap.isPositive_iff_complex _).mp (hp n) x
  have hr := (Complex.continuous_re.tendsto _).comp ht
  exact ⟨tendsto_nhds_unique_of_eventuallyEq ((Complex.continuous_ofReal.tendsto _).comp hr)
    ht (.of_forall fun n => (hn n).1), ge_of_tendsto hr (.of_forall fun n => (hn n).2)⟩

/-- Reconstruct the output without positing a channel or assuming purity. -/
theorem weak_limit [L.NeBot] (hs : ∀ n, State (T n))
    (h : ∀ x y, ∃ z, Tendsto (fun n => ⟪x, T n y⟫_ℂ) L (𝓝 z)) :
    ∃ ρ, Weak L T ρ ∧ ρ.IsPositive := by
  choose f hf using h
  have bound (x y : E) : ‖f x y‖ ≤ ‖x‖ * ‖y‖ :=
    le_of_tendsto (hf x y).norm (.of_forall fun n => matrix_bound (hs n) x y)
  have row (x : E) : ∃ u : E, ‖u‖ ≤ ‖x‖ ∧ ∀ y, ⟪u, y⟫_ℂ = f x y := by
    let g : E →ₗ[ℂ] ℂ := {
      toFun := f x
      map_add' := by
        intro y z
        apply tendsto_nhds_unique_of_eventuallyEq (hf x (y + z)) ((hf x y).add (hf x z))
        filter_upwards with n
        rw [map_add, inner_add_right]
      map_smul' := by
        intro c y
        change f x (c • y) = c * f x y
        apply tendsto_nhds_unique_of_eventuallyEq (hf x (c • y)) ((hf x y).const_mul c)
        filter_upwards with n
        rw [map_smul, inner_smul_right]
    }
    let B := g.mkContinuous ‖x‖ (bound x)
    refine ⟨(InnerProductSpace.toDual ℂ E).symm B, ?_,
      fun y => InnerProductSpace.toDual_symm_apply⟩
    rw [LinearIsometryEquiv.norm_map]
    exact B.opNorm_le_bound (norm_nonneg _) (bound x)
  choose u ub hu using row
  let A : E →ₗ[ℂ] E := {
    toFun := u
    map_add' := by
      intro x z
      apply ext_inner_right ℂ
      intro y
      rw [inner_add_left, hu, hu, hu]
      apply tendsto_nhds_unique_of_eventuallyEq (hf (x + z) y) ((hf x y).add (hf z y))
      filter_upwards with n
      rw [inner_add_left]
    map_smul' := by
      intro c x
      change u (c • x) = c • u x
      apply ext_inner_right ℂ
      intro y
      rw [inner_smul_left, hu, hu]
      apply tendsto_nhds_unique_of_eventuallyEq (hf (c • x) y) ((hf x y).const_mul (conj c))
      filter_upwards with n
      rw [inner_smul_left]
  }
  let B := A.mkContinuous 1 (fun x => by rw [one_mul]; exact ub x)
  have hw : Weak L T B.adjoint := by
    intro x y
    rw [ContinuousLinearMap.adjoint_inner_right]
    change Tendsto _ _ (𝓝 ⟪u x, y⟫_ℂ)
    rw [hu]
    exact hf x y
  exact ⟨_, hw, hw.positive fun n => (hs n).1⟩

section Compression

variable (b : HilbertBasis ι ℂ E) (s : Finset ι)

private def cut (v : E) := ∑ i ∈ s, ⟪b i, v⟫_ℂ • b i
def mass (ρ : E →L[ℂ] E) := ∑ i ∈ s, (⟪b i, ρ (b i)⟫_ℂ).re
private def mean (ρ A : E →L[ℂ] E) :=
  ∑ i ∈ s, ∑ j ∈ s, ⟪b j, A (b i)⟫_ℂ * ⟪b i, ρ (b j)⟫_ℂ

omit [CompleteSpace E] in
private theorem projection (v : E) :
    ‖cut b s v‖ ^ 2 = ∑ i ∈ s, ‖⟪b i, v⟫_ℂ‖ ^ 2 ∧
    ‖v - cut b s v‖ ^ 2 = ‖v‖ ^ 2 - ∑ i ∈ s, ‖⟪b i, v⟫_ℂ‖ ^ 2 := by
  classical
  have hc : ∀ i ∈ s, ⟪b i, cut b s v⟫_ℂ = ⟪b i, v⟫_ℂ := by
    intro i hi
    simp only [cut, inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    simp [hi]
  have h (y : E) (hy : ∀ i ∈ s, ⟪b i, y⟫_ℂ = ⟪b i, v⟫_ℂ) :
      RCLike.re ⟪cut b s v, y⟫_ℂ = ∑ i ∈ s, ‖⟪b i, v⟫_ℂ‖ ^ 2 := by
    rw [cut, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_smul_left, hy i hi, mul_comm]
    change (⟪b i, v⟫_ℂ * conj ⟪b i, v⟫_ℂ).re = _
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have h₁ := h _ hc
  rw [← norm_sq_eq_re_inner] at h₁
  refine ⟨h₁, ?_⟩
  rw [@norm_sub_sq ℂ, h₁, ← inner_conj_symm, RCLike.conj_re]
  rw [h v (fun _ _ => rfl)]
  ring

omit [CompleteSpace E] in
private theorem mean_sum {p : κ → E} (he : Expansion ρ p) (A : E →L[ℂ] E) :
    HasSum (fun i => ⟪cut b s (p i), A (cut b s (p i))⟫_ℂ) (mean b s ρ A) := by
  simp only [mean, cut, map_sum, sum_inner, inner_sum, map_smul, inner_smul_right,
    inner_smul_left, inner_conj_symm, Finset.mul_sum]
  apply hasSum_sum
  intro i _
  apply hasSum_sum
  intro j _
  convert! (he (b i) (b j)).mul_left ⟪b j, A (b i)⟫_ℂ using 1
  funext a
  ring

omit [CompleteSpace E] in
private theorem change_of_vector (x : E) {A : E →L[ℂ] E} {C : ℝ} (ha : ‖A‖ ≤ C) :
    ‖⟪x, A x⟫_ℂ - ⟪cut b s x, A (cut b s x)⟫_ℂ‖ ≤
      2 * C * (‖x‖ * ‖x - cut b s x‖) := by
  let y := cut b s x
  have hc := (norm_nonneg _).trans ha
  have hy : ‖y‖ ≤ ‖x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((projection b s x).1.le.trans
      (b.orthonormal.sum_inner_products_le x))
  have hn (z : E) : ‖A z‖ ≤ C * ‖z‖ :=
    (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have he : ⟪x, A x⟫_ℂ - ⟪y, A y⟫_ℂ = ⟪x - y, A x⟫_ℂ + ⟪y, A (x - y)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right, sub_add_sub_cancel]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hn x) (norm_nonneg _))) ((norm_inner_le_norm _ _).trans
    (mul_le_mul hy (hn (x - y)) (norm_nonneg _) (norm_nonneg _)))).trans_eq ?_
  unfold y
  ring

/-- Uniform error for a measurement on a finite output window. -/
theorem compression (hs : State ρ) {A : E →L[ℂ] E} {C : ℝ} (ha : ‖A‖ ≤ C) :
    ‖expectation b ρ A - mean b s ρ A‖ ≤ 2 * C * Real.sqrt (1 - mass b s ρ) := by
  obtain ⟨κ, p, he, hp⟩ := hs.decompose
  have hc := (norm_nonneg _).trans ha
  have hq : HasSum (fun i => ‖p i - cut b s (p i)‖ ^ 2) (1 - mass b s ρ) := by
    simp only [(projection b s _).2, mass]
    exact hp.sub (hasSum_sum fun i _ => he.diagonal (b i))
  have hm : HasSum (fun i => ⟪p i, A (p i)⟫_ℂ) (expectation b ρ A) := by
    rw [he.expectation_eq hp.summable]
    apply Summable.hasSum
    refine (hp.summable.mul_left ‖A‖).of_norm_bounded fun i => ?_
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (A.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))
  have hx : Tendsto (fun (w : Finset κ) => 2 * C *
      (Real.sqrt (∑ i ∈ w, ‖p i‖ ^ 2) * Real.sqrt (∑ i ∈ w, ‖p i - cut b s (p i)‖ ^ 2)))
      atTop (𝓝 (2 * C * Real.sqrt (1 - mass b s ρ))) := by
    simpa only [Real.sqrt_one, one_mul] using! (hp.sqrt.mul hq.sqrt).const_mul (2 * C)
  refine le_of_tendsto_of_tendsto' (hm.sub (mean_sum b s he A)).norm hx fun w => ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    fun i _ => change_of_vector b s (p i) ha).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt w (fun i => ‖p i‖)
    (fun i => ‖p i - cut b s (p i)‖)) (by positivity)

private def gap (ρ σ : E →L[ℂ] E) :=
  ∑ i ∈ s, ∑ j ∈ s, ‖⟪b i, ρ (b j)⟫_ℂ - ⟪b i, σ (b j)⟫_ℂ‖

omit [CompleteSpace E] in
private theorem mean_change {A : E →L[ℂ] E} {C : ℝ} (ha : ‖A‖ ≤ C) :
    ‖mean b s ρ A - mean b s σ A‖ ≤ C * gap b s ρ σ := by
  simp only [mean, gap, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [b.orthonormal.1 j, one_mul]
  exact (A.le_opNorm _).trans (by rw [b.orthonormal.1 i, mul_one]; exact ha)

omit [CompleteSpace E] in
private theorem Weak.gap_limit (h : Weak L T ρ) :
    Tendsto (fun n => gap b s (T n) ρ) L (𝓝 0) := by
  have hm (i j : ι) := ((h (b i) (b j)).sub
    (tendsto_const_nhds (x := ⟪b i, ρ (b j)⟫_ℂ))).norm
  simpa only [gap, sub_self, norm_zero, Finset.sum_const_zero] using!
    tendsto_finsetSum s (fun i _ => tendsto_finsetSum s (fun j _ => hm i j))

omit [CompleteSpace E] in
theorem Weak.mass_limit (h : Weak L T ρ) :
    Tendsto (fun n => mass b s (T n)) L (𝓝 (mass b s ρ)) :=
  tendsto_finsetSum s fun i _ => (Complex.continuous_re.tendsto _).comp (h (b i) (b i))

/-- Probabilities in the tails control the error uniformly in the
observable. The state and the reference are fixed before taking limits. -/
theorem Weak.uniform (h : Weak L T ρ) (ht : ∀ n, State (T n)) (hr : State ρ)
    (C : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in L, ∀ A : E →L[ℂ] E, ‖A‖ ≤ C →
      ‖expectation b (T n) A - expectation b ρ A‖ < ε := by
  have hm : Tendsto (fun w => mass b w ρ) atTop (𝓝 1) := hr.trace b
  have hv : Tendsto (fun w => 2 * C * Real.sqrt (1 - mass b w ρ)) atTop (𝓝 0) := by
    simpa only [sub_self, Real.sqrt_zero, mul_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hm).sqrt.const_mul (2 * C)
  obtain ⟨w, hw⟩ := (hv.eventually (gt_mem_nhds (half_pos hε))).exists
  let d (σ : E →L[ℂ] E) := 2 * C * Real.sqrt (1 - mass b w σ)
  change d ρ < ε / 2 at hw
  have hx : Tendsto (fun n => d (T n)) L (𝓝 (d ρ)) :=
    (tendsto_const_nhds.sub (h.mass_limit b w)).sqrt.const_mul _
  have hy := ((hx.add ((h.gap_limit b w).const_mul C)).add (tendsto_const_nhds (x := d ρ)))
  have hh : d ρ + C * 0 + d ρ < ε := by linarith
  filter_upwards [hy.eventually (gt_mem_nhds hh)] with n hn
  intro A ha
  have he : expectation b (T n) A - expectation b ρ A =
      (expectation b (T n) A - mean b w (T n) A) +
      (mean b w (T n) A - mean b w ρ A) +
      (mean b w ρ A - expectation b ρ A) := by
    rw [sub_add_sub_cancel, sub_add_sub_cancel]
  rw [he]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (compression b w (ht n) ha)
      (mean_change b w ha))) ?_)) hn
  rw [norm_sub_rev]
  exact compression b w hr ha

end Compression

end
end FromAxioms.EvaporationWeak
