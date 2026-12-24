import math.EvaporationDensity
import math.EvaporationDecoupling
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The reduced dynamics on joint density operators

Coordinates in an orthonormal basis of the finite reference identify
the Hilbert tensor product with a finite Hilbert sum. At each cutoff we
define the full amplified channel by its Kraus operators. All tests here
are made on actual positive trace-one continuous operators. Convergence
is uniform over the observable unit ball for each fixed joint input.
-/

namespace Theory.EvaporationOperators
open Filter EvaporationDensity EvaporationRecords EvaporationEndpoint
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

abbrev Joint (R E : Type) [NormedAddCommGroup E] := PiLp 2 (fun _ : R => E)

variable {H K R J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Fintype R] [Fintype J]

/-- B tensor the identity of the reference. -/
def amplify (R : Type) [Fintype R] (B : H →L[ℂ] K) : Joint R H →L[ℂ] Joint R K := by
  let T : Joint R H →ₗ[ℂ] Joint R K := {
    toFun := fun q => WithLp.toLp 2 fun r => B (q r)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp
  }
  refine T.mkContinuous ‖B‖ (fun q => ?_)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (B.le_opNorm _)

theorem amplify_apply (B : H →L[ℂ] K) (q : Joint R H) (r : R) :
    amplify R B q r = B (q r) := rfl

theorem amplify_norm (V : H →ₗᵢ[ℂ] K) (q : Joint R H) :
    ‖amplify R V.toContinuousLinearMap q‖ = ‖q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, amplify_apply, LinearIsometry.coe_toContinuousLinearMap,
    V.norm_map]

def branch (S : Emission H K J) (j : Option J) : H →L[ℂ] K :=
  (S.op j).mkContinuous 1 (fun ψ => by
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← S.sum_norm ψ]
    exact Finset.single_le_sum (f := fun k => ‖S.op k ψ‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

theorem branch_apply (S : Emission H K J) (j : Option J) (ψ : H) :
    branch S j ψ = S.op j ψ := rfl

theorem amplify_balance (S : Emission H K J) (q : Joint R H) :
    ∑ j, ‖amplify R (branch S j) q‖ ^ 2 = ‖q‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, amplify_apply, branch_apply]
  rw [Finset.sum_comm]
  simp only [S.sum_norm]

variable [CompleteSpace H] [CompleteSpace K]

/-- The partial trace of the regulated evolution, keeping the reference. -/
def radiation (S : Emission H K J) (ρ : Joint R H →L[ℂ] Joint R H) :
    Joint R K →L[ℂ] Joint R K :=
  discard (fun j => amplify R (branch S j)) ρ

/-- The candidate output (V ⊗ I) ρ (V ⊗ I)†. -/
def conjugation (V : H →ₗᵢ[ℂ] K) (ρ : Joint R H →L[ℂ] Joint R H) :
    Joint R K →L[ℂ] Joint R K :=
  let T := amplify R V.toContinuousLinearMap
  T ∘L ρ ∘L T.adjoint

theorem completely_positive (S : Emission H K J) {ρ : Joint R H →L[ℂ] Joint R H}
    (hp : ρ.IsPositive) : (radiation S ρ).IsPositive :=
  discard_positive _ hp

theorem channel_state (S : Emission H K J) {ρ : Joint R H →L[ℂ] Joint R H}
    (h : State ρ) : State (radiation S ρ) :=
  discard_state _ (amplify_balance S) h

theorem ideal_state (V : H →ₗᵢ[ℂ] K) {ρ : Joint R H →L[ℂ] Joint R H}
    (h : State ρ) : State (conjugation V ρ) :=
  h.push _ (amplify_norm V)

theorem radiation_linear (S : Emission H K J) (c : ℂ)
    (ρ σ : Joint R H →L[ℂ] Joint R H) :
    radiation S (c • ρ + σ) = c • radiation S ρ + radiation S σ := by
  apply ContinuousLinearMap.ext
  intro q
  simp only [radiation, EvaporationDensity.discard, sum_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, map_add, map_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

/-- Operational equality of the late output with a particular operator.
The test is uniform on each bounded ball for one fixed input state. -/
def Observed {α : Type} {I : α → Type} [∀ n, Fintype (I n)]
    (L : Filter α) (S : ∀ n, Emission H K (I n))
    (ρ : Joint R H →L[ℂ] Joint R H) (σ : Joint R K →L[ℂ] Joint R K) : Prop :=
  ∀ (κ : Type) (b : HilbertBasis κ ℂ (Joint R K)), ∀ C : ℝ, 0 ≤ C →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in L, ∀ A : Joint R K →L[ℂ] Joint R K, ‖A‖ ≤ C →
      ‖expectation b (radiation (S n) ρ) A - expectation b σ A‖ < ε

def AllReferences {α : Type} {I : α → Type} [∀ n, Fintype (I n)]
    (L : Filter α) (S : ∀ n, Emission H K (I n)) (V : H →ₗᵢ[ℂ] K) : Prop :=
  ∀ (R : Type) [Fintype R] (ρ : Joint R H →L[ℂ] Joint R H),
    State ρ → Observed L S ρ (conjugation V ρ)

variable {α : Type} {I : α → Type} [∀ n, Fintype (I n)] {L : Filter α}
    {S : ∀ n, Emission H K (I n)}
    {ρ : Joint R H →L[ℂ] Joint R H} {σ τ : Joint R K →L[ℂ] Joint R K}

omit [CompleteSpace H] in
theorem expectation_rankOne {κ : Type} (b : HilbertBasis κ ℂ K) {σ : K →L[ℂ] K}
    (hs : State σ) (x y : K) :
    expectation b σ (InnerProductSpace.rankOne ℂ y x) = ⟪x, σ y⟫_ℂ := by
  obtain ⟨ι, p, he, hp⟩ := hs.decompose
  rw [he.expectation_eq hp.summable, ← (he x y).tsum_eq]
  simp only [InnerProductSpace.rankOne_apply, inner_smul_right]

theorem Observed.matrix (h : Observed L S ρ σ) (hr : State ρ) (hs : State σ)
    (x y : Joint R K) :
    Tendsto (fun n => ⟪x, radiation (S n) ρ y⟫_ℂ) L (𝓝 ⟪x, σ y⟫_ℂ) := by
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis ℂ (Joint R K)
  let A := InnerProductSpace.rankOne ℂ y x
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h κ b ‖A‖ (norm_nonneg _) ε hε] with n hn
  rw [dist_eq_norm, ← expectation_rankOne b hs,
    ← expectation_rankOne b (channel_state (S n) hr)]
  exact hn A le_rfl

theorem Observed.unique [L.NeBot] (h : Observed L S ρ σ) (g : Observed L S ρ τ)
    (hr : State ρ) (hs : State σ) (ht : State τ) : σ = τ := by
  apply ContinuousLinearMap.ext
  intro y
  exact ext_inner_left ℂ fun x => tendsto_nhds_unique (h.matrix hr hs x y) (g.matrix hr ht x y)

omit [CompleteSpace H] [CompleteSpace K] in
theorem single_left [DecidableEq R] (i : R) (x : K) (q : Joint R K) :
    ⟪PiLp.single 2 i x, q⟫_ℂ = ⟪x, q i⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [CompleteSpace H] [CompleteSpace K] in
private theorem single_right [DecidableEq R] (i : R) (x : K) (q : Joint R K) :
    ⟪q, PiLp.single 2 i x⟫_ℂ = ⟪q i, x⟫_ℂ := by
  rw [← inner_conj_symm, single_left, inner_conj_symm]

theorem pure_block (S : Emission H K J) [DecidableEq R] (q : Joint R H)
    (i j : R) (x y : K) :
    ⟪PiLp.single 2 i x, radiation S (InnerProductSpace.rankOne ℂ q q)
      (PiLp.single 2 j y)⟫_ℂ = S.radiation (q i) (q j) x y := by
  simp only [radiation, EvaporationDensity.discard, sum_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.rankOne_apply, map_smul, inner_sum, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, single_left, single_right, amplify_apply,
    branch_apply, mul_comm (⟪_, y⟫_ℂ)]
  rw [Fintype.sum_option]
  rfl

theorem pure_block_ideal (V : H →ₗᵢ[ℂ] K) [DecidableEq R] (q : Joint R H)
    (i j : R) (x y : K) :
    ⟪PiLp.single 2 i x, conjugation V (InnerProductSpace.rankOne ℂ q q)
      (PiLp.single 2 j y)⟫_ℂ = ⟪x, V (q i)⟫_ℂ * ⟪V (q j), y⟫_ℂ := by
  simp only [conjugation, ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
    map_smul, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, single_left,
    single_right, amplify_apply, LinearIsometry.coe_toContinuousLinearMap, mul_comm]

theorem matrix_of_all {V : H →ₗᵢ[ℂ] K} (h : AllReferences L S V) :
    MatrixLimit L (fun n => (S n).radiation) (fun ψ χ x y => ⟪x, V ψ⟫_ℂ * ⟪V χ, y⟫_ℂ) := by
  intro ψ χ x y
  let w : Joint (Fin 2) H := WithLp.toLp 2 fun i => if i = 0 then ψ else χ
  have hw0 : w 0 = ψ := by simp [w]
  have hw1 : w 1 = χ := by simp [w]
  by_cases hz : w = 0
  · rw [← hw0, ← hw1, hz]
    simp [Emission.radiation, Emission.clean]
    exact tendsto_const_nhds
  let c := (‖w‖ : ℂ)⁻¹
  have hc : c ≠ 0 := by simp [c, hz]
  have hw : ‖c • w‖ = 1 := by simp [c, norm_smul, hz]
  have hp := pure_state (c • w) hw
  have hh := (h (Fin 2) _ hp).matrix hp (ideal_state V hp)
    (PiLp.single 2 0 x) (PiLp.single 2 1 y)
  have hs {J : Type} [Fintype J] (T : Emission H K J) :
      T.radiation (c • ψ) (c • χ) x y = (c * conj c) * T.radiation ψ χ x y := by
    unfold Emission.radiation Emission.clean
    simp only [map_smul, inner_smul_right, inner_smul_left, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intros
      ring
  simp only [pure_block, pure_block_ideal, PiLp.smul_apply, hw0, hw1] at hh
  simp only [hs, map_smul, inner_smul_right, inner_smul_left,
    mul_mul_mul_comm c _ (conj c)] at hh
  have hc' : c * conj c ≠ 0 := mul_ne_zero hc (by simpa using hc)
  simpa only [inv_mul_cancel_left₀ hc'] using hh.const_mul ((c * conj c)⁻¹)

end
end Theory.EvaporationOperators

/-!
## Reading the outgoing and inaccessible subsystems

A joint vector has an inaccessible vacuum component and finitely many
other orthogonal components at any one cutoff. Localized remnants are a
specified subset of these components. The output basis is transported
back by the free radiation clock before comparing different times.
-/

namespace Theory.EvaporationReadout
open EvaporationOperators EvaporationRecords
open scoped InnerProductSpace
noncomputable section

abbrev Total (K J : Type) [NormedAddCommGroup K] := Joint (Option J) K

/-- A detector of localized residual objects, plus the energy of every
inaccessible outcome. Zero energy labels are deliberately permitted.
The set of localized labels can be empty. No condition asks the detector
to respond to an object that is present. -/
structure Detector (J : Type) where
  cost : J → ℝ
  nonneg : ∀ j, 0 ≤ cost j
  localized : Finset J

variable {H K J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Fintype J]
    (D : Detector J) (T : H →ₗᵢ[ℂ] Total K J) (B : K ≃ₗᵢ[ℂ] K)

def component (i : Option J) : H →ₗ[ℂ] K :=
  B.toLinearEquiv.toLinearMap.comp
    ((LinearMap.proj i).comp ((WithLp.linearEquiv 2 ℂ (Option J → K)).toLinearMap.comp
      T.toLinearMap))

theorem component_apply (i : Option J) (ψ : H) :
    component T B i ψ = B (T ψ i) := rfl

/-- The normalization used in the channel construction is a theorem of
the joint kinematics. There is no condition on a limiting radiation map. -/
theorem balance (ψ : H) :
    ‖component T B none ψ‖ ^ 2 + (∑ i, ‖component T B (some i) ψ‖ ^ 2) = ‖ψ‖ ^ 2 := by
  have ht := PiLp.norm_sq_eq_of_L2 _ (T ψ)
  rw [LinearIsometry.norm_map, Fintype.sum_option] at ht
  simpa only [component_apply, LinearIsometryEquiv.norm_map] using ht.symm

def read : Emission H K J where
  empty := component T B none
  branch j := component T B (some j)
  cost := D.cost
  nonneg := D.nonneg
  remnants := D.localized
  balance := balance T B

theorem op (i : Option J) (ψ : H) :
    (read D T B).op i ψ = B (T ψ i) := by cases i <;> rfl

theorem residual (ψ : H) :
    (read D T B).residual ψ = ∑ i, D.cost i * ‖T ψ (some i)‖ ^ 2 := by
  simp only [Emission.residual, read, component_apply, LinearIsometryEquiv.norm_map]

theorem remnant (ψ : H) :
    (read D T B).remnant ψ = ∑ i ∈ D.localized, ‖T ψ (some i)‖ ^ 2 := by
  simp only [Emission.remnant, read, component_apply, LinearIsometryEquiv.norm_map]

/-- A detector acting on the actual outgoing system, evaluated on a
pure collapse state with every hidden label summed out. -/
def measure (A : K →L[ℂ] K) (ψ : H) :=
  ∑ i, ⟪B (T ψ i), A (B (T ψ i))⟫_ℂ

theorem rank_one (ψ : H) (x y : K) :
    measure T B (InnerProductSpace.rankOne ℂ y x) ψ = (read D T B).radiation ψ ψ x y := by
  simp only [measure, InnerProductSpace.rankOne_apply, inner_smul_right, Fintype.sum_option,
    Emission.radiation, Emission.clean, read, component_apply]

theorem identity (ψ : H) : measure T B 1 ψ = (‖ψ‖ : ℂ) ^ 2 := by
  simp only [measure, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    LinearIsometryEquiv.norm_map]
  have ht := PiLp.norm_sq_eq_of_L2 _ (T ψ)
  rw [LinearIsometry.norm_map] at ht
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal] using
    congrArg Complex.ofReal ht.symm

end
end Theory.EvaporationReadout

/-!
## Convergence on every joint state and all bounded measurements

We turn convergence of the pure-input kernels to one isometry into
convergence on arbitrary density operators. The error bounds do not
depend on the number of inaccessible records or the chosen observable.
The reference is fixed and finite. The input is fixed before the limit.
-/

namespace Theory.EvaporationOperators
open Filter EvaporationDensity EvaporationRecords EvaporationEndpoint
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K R J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Fintype R] [Fintype J]

private theorem bilinear (A : K →L[ℂ] K) {C : ℝ} (hc : ‖A‖ ≤ C) (x y : K) :
    ‖⟪x, A y⟫_ℂ‖ ≤ C * (‖x‖ * ‖y‖) := by
  have h := (A.le_opNorm y).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rw [mul_left_comm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

private theorem estimate (A : K →L[ℂ] K) {C d : ℝ} (hc : ‖A‖ ≤ C) (hd : 0 ≤ d)
    (x y : J → K) (hx : ∑ j, ‖x j‖ ^ 2 = d ^ 2) (hy : ∑ j, ‖y j‖ ^ 2 = d ^ 2) :
    ‖(∑ j, ⟪x j, A (x j)⟫_ℂ) - (∑ j, ⟪y j, A (y j)⟫_ℂ)‖ ≤
      2 * C * d * Real.sqrt (∑ j, ‖x j - y j‖ ^ 2) := by
  have ht : 0 ≤ C := le_trans (norm_nonneg _) hc
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h (j : J) :
      ‖⟪x j, A (x j)⟫_ℂ - ⟪y j, A (y j)⟫_ℂ‖ ≤
        C * (‖x j - y j‖ * ‖x j‖) + C * (‖y j‖ * ‖x j - y j‖) := by
    have he : ⟪x j, A (x j)⟫_ℂ - ⟪y j, A (y j)⟫_ℂ =
        ⟪x j - y j, A (x j)⟫_ℂ + ⟪y j, A (x j - y j)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right, sub_add_sub_cancel]
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (bilinear A hc _ _) (bilinear A hc _ _))
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h₁ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖x j - y j‖) (fun j => ‖x j‖)
  have h₂ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖y j‖) (fun j => ‖x j - y j‖)
  rw [hx, Real.sqrt_sq hd] at h₁
  rw [hy, Real.sqrt_sq hd] at h₂
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ ht) (mul_le_mul_of_nonneg_left h₂ ht)).trans_eq ?_
  ring

private theorem diagonal_bound (A : K →L[ℂ] K) {C : ℝ} (hc : ‖A‖ ≤ C) (x : J → K) :
    ‖∑ j, ⟪x j, A (x j)⟫_ℂ‖ ≤ C * ∑ j, ‖x j‖ ^ 2 := by
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
    rw [sq]
    exact bilinear A hc _ _)

def jointError (S : Emission H K J) (u : Hidden J) (V : H →ₗᵢ[ℂ] K) (q : Joint R H) : ℝ :=
  ∑ r, S.mismatch u (q r) (V (q r))

private theorem jointError_eq (S : Emission H K J) (u : Hidden J)
    (V : H →ₗᵢ[ℂ] K) (q : Joint R H) :
    jointError S u V q =
      ∑ j, ‖amplify R (branch S j) q - u j • amplify R V.toContinuousLinearMap q‖ ^ 2 := by
  simp only [jointError, Emission.mismatch, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, PiLp.smul_apply,
    amplify_apply, branch_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [Finset.sum_comm]

private theorem product_norm {u : Hidden J} (hu : ‖u‖ = 1) (z : K) :
    ∑ j, ‖u j • z‖ ^ 2 = ‖z‖ ^ 2 := by
  simp only [norm_smul, mul_pow, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, hu, one_pow,
    one_mul]

private theorem product_mean {u : Hidden J} (hu : ‖u‖ = 1) (z : K) (A : K →L[ℂ] K) :
    ∑ j, ⟪u j • z, A (u j • z)⟫_ℂ = ⟪z, A z⟫_ℂ := by
  have h : ∑ j, u j * conj (u j) = 1 := by
    have he := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
    rw [hu, RCLike.ofReal_one, one_pow, PiLp.inner_apply] at he
    simpa only [RCLike.inner_apply] using he
  simp only [map_smul, inner_smul_right, inner_smul_left, ← mul_assoc, ← Finset.sum_mul,
    h, one_mul]

/-- A measurement error estimate for a pure joint input of any norm. -/
theorem joint_estimate (S : Emission H K J) {u : Hidden J} (hu : ‖u‖ = 1)
    (V : H →ₗᵢ[ℂ] K) (q : Joint R H) (A : Joint R K →L[ℂ] Joint R K)
    {C : ℝ} (hc : ‖A‖ ≤ C) :
    ‖(∑ j, ⟪amplify R (branch S j) q, A (amplify R (branch S j) q)⟫_ℂ) -
      ⟪amplify R V.toContinuousLinearMap q, A (amplify R V.toContinuousLinearMap q)⟫_ℂ‖ ≤
      2 * C * ‖q‖ * Real.sqrt (jointError S u V q) := by
  have h := estimate A hc (norm_nonneg q) (fun j => amplify R (branch S j) q)
    (fun j => u j • amplify R V.toContinuousLinearMap q) (amplify_balance S q)
    (by rw [product_norm hu, amplify_norm])
  rw [product_mean hu, ← jointError_eq] at h
  exact h

private theorem joint_bound (S : Emission H K J) {u : Hidden J} (hu : ‖u‖ = 1)
    (V : H →ₗᵢ[ℂ] K) (q : Joint R H) :
    Real.sqrt (jointError S u V q) ≤ 2 * ‖q‖ := by
  let x (j : Option J) := amplify R (branch S j) q
  let y (j : Option J) := u j • amplify R V.toContinuousLinearMap q
  have hx : ∑ j, ‖x j‖ ^ 2 = ‖q‖ ^ 2 := amplify_balance S q
  have hy : ∑ j, ‖y j‖ ^ 2 = ‖q‖ ^ 2 := by unfold y; rw [product_norm hu, amplify_norm]
  have h (j : Option J) : ‖x j - y j‖ ^ 2 ≤ 2 * ‖x j‖ ^ 2 + 2 * ‖y j‖ ^ 2 := by
    refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_sub_le (x j) (y j))).trans ?_
    nlinarith [sq_nonneg (‖x j‖ - ‖y j‖)]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [jointError_eq]
  refine (Finset.sum_le_sum (fun j _ => h j)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy]
  ring

variable {α : Type} {I : α → Type} [∀ n, Fintype (I n)] {L : Filter α}
    {S : ∀ n, Emission H K (I n)} {V : H →ₗᵢ[ℂ] K}

private theorem error_tendsto {ι : Type} {p : ι → Joint R H}
    (hp : Summable fun i => ‖p i‖ ^ 2) (C : ℝ) (hc : 0 ≤ C)
    (u : ∀ n, Hidden (I n)) (hu : ∀ n, ‖u n‖ = 1)
    (he : ∀ ψ, Tendsto (fun n => (S n).mismatch (u n) ψ (V ψ)) L (𝓝 0)) :
    Tendsto (fun n => ∑' i, 2 * C * ‖p i‖ * Real.sqrt (jointError (S n) (u n) V (p i)))
      L (𝓝 0) ∧
    ∀ n, Summable (fun i => 2 * C * ‖p i‖ * Real.sqrt (jointError (S n) (u n) V (p i))) := by
  let f (n : α) (i : ι) := 2 * C * ‖p i‖ * Real.sqrt (jointError (S n) (u n) V (p i))
  have bound (n : α) (i : ι) : ‖f n i‖ ≤ 4 * C * ‖p i‖ ^ 2 := by
    unfold f
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (joint_bound (S n) (hu n) V (p i))
      (show 0 ≤ 2 * C * ‖p i‖ by positivity)).trans_eq ?_
    ring
  have pointwise (i : ι) : Tendsto (fun n => f n i) L (𝓝 0) := by
    have hz : Tendsto (fun n => jointError (S n) (u n) V (p i)) L (𝓝 0) := by
      simpa only [jointError, Finset.sum_const_zero] using
        (tendsto_finsetSum Finset.univ (fun r _ => he (p i r)))
    simpa only [Real.sqrt_zero, mul_zero] using hz.sqrt.const_mul (2 * C * ‖p i‖)
  have hh := hp.mul_left (4 * C)
  refine ⟨?_, fun n => hh.of_norm_bounded (bound n)⟩
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) hh
    pointwise (.of_forall bound)
  simpa only [tsum_zero] using ht

variable [CompleteSpace H] [CompleteSpace K]

/-- A common hidden vector with vanishing joint error suffices even for
an infinite-rank mixed state entangled with a finite reference. -/
theorem all_of_product (u : ∀ n, Hidden (I n)) (hu : ∀ n, ‖u n‖ = 1)
    (he : ∀ ψ, Tendsto (fun n => (S n).mismatch (u n) ψ (V ψ)) L (𝓝 0)) :
    AllReferences L S V := by
  intro R _ ρ hr κ b C hc ε hε
  obtain ⟨ι, p, hv, hp⟩ := hr.decompose
  obtain ⟨ht, hs⟩ := error_tendsto hp.summable C hc u hu he
  let T := amplify R V.toContinuousLinearMap
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro A hA
  let B (j : Option (I n)) := amplify R (branch (S n) j)
  let f (i : ι) := ∑ j, ⟪B j (p i), A (B j (p i))⟫_ℂ
  let g (i : ι) := ⟪T (p i), A (T (p i))⟫_ℂ
  have hf : Summable f := by
    apply (hp.summable.mul_left C).of_norm_bounded
    intro i
    rw [← amplify_balance (S n) (p i)]
    exact diagonal_bound A hA (fun j => B j (p i))
  have hg : Summable g := by
    apply (hp.summable.mul_left C).of_norm_bounded
    intro i
    simpa only [T, amplify_norm, ← sq] using bilinear A hA (T (p i)) (T (p i))
  rw [radiation, hv.discard_expectation hp.summable, conjugation,
    (hv.conjugate T).expectation_eq (summable_images hp.summable T)]
  change ‖(∑' i, f i) - ∑' i, g i‖ < ε
  rw [← hf.tsum_sub hg]
  have bound (i : ι) : ‖f i - g i‖ ≤ 2 * C * ‖p i‖ * Real.sqrt (jointError (S n) (u n) V (p i)) :=
    joint_estimate (S n) (hu n) V (p i) A hA
  have hsub : Summable (fun i => ‖f i - g i‖) := (hf.sub hg).norm
  exact lt_of_le_of_lt ((norm_tsum_le_tsum_norm hsub).trans (hsub.tsum_le_tsum bound (hs n))) hn

/-- No a priori matrix limit, phase convention, or separability is
needed for this equivalence. -/
theorem all_iff_matrix [Nontrivial H] (V : H →ₗᵢ[ℂ] K) :
    AllReferences L S V ↔
      MatrixLimit L (fun n => (S n).radiation)
        (fun ψ χ x y => ⟪x, V ψ⟫_ℂ * ⟪V χ, y⟫_ℂ) := by
  refine ⟨matrix_of_all, fun hf => ?_⟩
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : H)
  let a := (‖a₀‖ : ℂ)⁻¹ • a₀
  have ha : ‖a‖ = 1 := by simp [a, norm_smul, ha₀]
  have hc (ψ : H) :
      Tendsto (fun n => ((S n).radiation ψ a (V ψ) (V a)).re) L (𝓝 (‖ψ‖ ^ 2)) := by
    have h := (Complex.continuous_re.tendsto _).comp (hf ψ a (V ψ) (V a))
    dsimp only at h
    rw [V.inner_map_map, V.inner_map_map, inner_self_eq_norm_sq_to_K a, ha,
      RCLike.ofReal_one, one_pow, mul_one] at h
    have he : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [he] at h
    exact h
  obtain ⟨u, hu, he⟩ := factor_joint a ha V hc
  exact all_of_product u hu he

/-- For a convergent family the equation on every density operator
with a finite reference is equivalent to the endpoint kernel identity. -/
theorem all_iff_kernel [Nontrivial H] [L.NeBot] (V : H →ₗᵢ[ℂ] K)
    {Φ : H → H → K → K → ℂ} (hf : MatrixLimit L (fun n => (S n).radiation) Φ) :
    AllReferences L S V ↔ ∀ ψ χ x y, Φ ψ χ x y = ⟪x, V ψ⟫_ℂ * ⟪V χ, y⟫_ℂ := by
  rw [all_iff_matrix]
  constructor
  · intro h ψ χ x y
    exact tendsto_nhds_unique (hf ψ χ x y) (h ψ χ x y)
  · intro h ψ χ x y
    dsimp only
    rw [← h]
    exact hf ψ χ x y

end
end Theory.EvaporationOperators
