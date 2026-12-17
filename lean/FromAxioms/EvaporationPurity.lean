import FromAxioms.EvaporationDecoupling

/-!
# Purity tests with one fixed input and a reference qubit

The test uses the limiting radiation matrix elements in a fixed basis.
Take the physical limit before enlarging the finite set of output modes.
The trace is never used to renormalize the measured output.

With joint probability conservation, the maximum possible purity for all
these probes forces both retention of probability and a common hidden ray.
-/

namespace FromAxioms.EvaporationRecords
open Filter EvaporationEndpoint
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {ι α : Type} {J : α → Type} [∀ n, Fintype (J n)] {L : Filter α}
    {S : ∀ n, Emission H K (J n)}
    (b : HilbertBasis ι ℂ K) (Φ : H → H → K → K → ℂ)

/-- Squared Hilbert-Schmidt norm of a block restricted to a finite window. -/
def blockSquare (ψ χ : H) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, ‖Φ ψ χ (b i) (b j)‖ ^ 2

/-- Purity of the compressed output on radiation and reference for
ψ ⊗ |0⟩ + a ⊗ |1⟩, before division by the squared input weight. -/
def qubitPurity (ψ a : H) (s : Finset ι) : ℝ :=
  blockSquare b Φ ψ ψ s + blockSquare b Φ ψ a s +
  blockSquare b Φ a ψ s + blockSquare b Φ a a s

def PureWithQubit (a : H) : Prop :=
  ∀ ψ, Tendsto (qubitPurity b Φ ψ a) atTop (𝓝 ((‖ψ‖ ^ 2 + ‖a‖ ^ 2) ^ 2))

namespace Purity

def weight (ψ : H) (s : Finset ι) : ℝ := ∑ i ∈ s, (Φ ψ ψ (b i) (b i)).re

variable {Φ}

private theorem weight_of_trace (ht : CompleteTrace b Φ) (ψ : H) :
    Tendsto (weight b Φ ψ) atTop (𝓝 (‖ψ‖ ^ 2)) := by
  have h := (Complex.continuous_re.tendsto _).comp (show Tendsto
    (fun s : Finset ι => ∑ i ∈ s, Φ ψ ψ (b i) (b i)) atTop (𝓝 ⟪ψ, ψ⟫_ℂ) from ht ψ ψ)
  have he : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [Function.comp_def, Complex.re_sum, he] at h
  exact h

theorem pure_of_isometry (V : H →ₗᵢ[ℂ] K)
    (hV : ∀ ψ χ x y, Φ ψ χ x y = ⟪x, V ψ⟫_ℂ * ⟪V χ, y⟫_ℂ)
    (ht : CompleteTrace b Φ) (a : H) : PureWithQubit b Φ a := by
  have he (ψ χ : H) (s : Finset ι) :
      blockSquare b Φ ψ χ s = weight b Φ ψ s * weight b Φ χ s := by
    unfold weight blockSquare
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hV, hV, hV, ← inner_conj_symm (V ψ) (b i), ← inner_conj_symm (V χ) (b j),
      Complex.mul_conj, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re,
      norm_mul, Complex.norm_conj, mul_pow, Complex.sq_norm, Complex.sq_norm]
  intro ψ
  have h := ((weight_of_trace b ht ψ).add (weight_of_trace b ht a)).pow 2
  refine h.congr' (.of_forall fun s => ?_)
  simp only [qubitPurity, he]
  ring

private theorem emission_weight {I : Type} [Fintype I] (T : Emission H K I)
    (ψ : H) (s : Finset ι) : weight b T.radiation ψ s ≤ ‖ψ‖ ^ 2 := by
  have he (i : ι) : (T.radiation ψ ψ (b i) (b i)).re =
      ∑ j, ‖⟪b i, T.op j ψ⟫_ℂ‖ ^ 2 := by
    rw [← T.gram]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).trans (EuclideanSpace.norm_sq_eq _)
  simp_rw [weight, he]
  rw [Finset.sum_comm, ← T.sum_norm ψ]
  exact Finset.sum_le_sum fun _ _ => b.orthonormal.sum_inner_products_le _

private theorem diag_limit
    (hf : MatrixLimit L (fun n => (S n).radiation) Φ) (ψ : H) (x : K) :
    Tendsto (fun n => ‖(S n).slice ψ x‖ ^ 2) L (𝓝 (Φ ψ ψ x x).re) := by
  apply ((Complex.continuous_re.tendsto _).comp (hf ψ ψ x x)).congr'
  filter_upwards with n
  dsimp only [Function.comp_apply]
  rw [← (S n).gram]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

variable [L.NeBot]

private theorem weight_bounds (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    (ψ : H) (s : Finset ι) : 0 ≤ weight b Φ ψ s ∧ weight b Φ ψ s ≤ ‖ψ‖ ^ 2 := by
  have h : Tendsto (fun n => weight b (S n).radiation ψ s) L (𝓝 (weight b Φ ψ s)) :=
    tendsto_finsetSum _ fun i _ => (Complex.continuous_re.tendsto _).comp (hf ψ ψ (b i) (b i))
  exact ⟨Finset.sum_nonneg fun i _ => ge_of_tendsto (diag_limit hf ψ (b i))
    (.of_forall fun _ => sq_nonneg _),
    le_of_tendsto h (.of_forall fun n => emission_weight b (S n) ψ s)⟩

private theorem cauchy (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    (ψ χ : H) (x y : K) :
    ‖Φ ψ χ x y‖ ^ 2 ≤ (Φ ψ ψ x x).re * (Φ χ χ y y).re := by
  apply le_of_tendsto_of_tendsto ((hf ψ χ x y).norm.pow 2)
    ((diag_limit hf ψ x).mul (diag_limit hf χ y))
  filter_upwards with n
  rw [← (S n).gram, mul_comm, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_inner_le_norm _ _)

private theorem block_le (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    (ψ χ : H) (s : Finset ι) :
    blockSquare b Φ ψ χ s ≤ weight b Φ ψ s * weight b Φ χ s := by
  unfold blockSquare weight
  rw [Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => cauchy hf _ _ _ _

private theorem purity_le (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    (ψ a : H) (s : Finset ι) :
    qubitPurity b Φ ψ a s ≤ (weight b Φ ψ s + weight b Φ a s) ^ 2 := by
  unfold qubitPurity
  linarith only [block_le b hf ψ ψ s, block_le b hf ψ a s,
    block_le b hf a ψ s, block_le b hf a a s]

theorem weight_tendsto (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    {a : H} (hp : PureWithQubit b Φ a) (ψ : H) :
    Tendsto (weight b Φ ψ) atTop (𝓝 (‖ψ‖ ^ 2)) := by
  have h := (hp ψ).sqrt.sub_const (‖a‖ ^ 2)
  rw [Real.sqrt_sq (by positivity), add_sub_cancel_right] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    _ (fun s => (weight_bounds b hf ψ s).2)
  intro s
  have hle := Real.sqrt_le_sqrt (purity_le b hf ψ a s)
  rw [Real.sqrt_sq (add_nonneg (weight_bounds b hf ψ s).1 (weight_bounds b hf a s).1)] at hle
  exact sub_le_iff_le_add.mpr (hle.trans (add_le_add_right (weight_bounds b hf a s).2 _))

private theorem slice_linear {I : Type} [Fintype I] (T : Emission H K I) (x : K) :
    ∃ A : H →ₗ[ℂ] Hidden I, ∀ ψ, A ψ = T.slice ψ x := by
  refine ⟨{ toFun := fun ψ => T.slice ψ x, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro ψ χ
    ext i
    simp [Emission.slice_apply, inner_add_right]
  · intro c ψ
    ext i
    simp [Emission.slice_apply, inner_smul_right]

private theorem polarize (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    (ψ χ : H) (x : K) :
    Φ ψ χ x x =
      ((↑(Φ (χ + ψ) (χ + ψ) x x).re - ↑(Φ (χ - ψ) (χ - ψ) x x).re) +
      (↑(Φ (χ - Complex.I • ψ) (χ - Complex.I • ψ) x x).re -
       ↑(Φ (χ + Complex.I • ψ) (χ + Complex.I • ψ) x x).re) * Complex.I) / 4 := by
  have h (v : H) := (diag_limit hf v x).ofReal
  apply tendsto_nhds_unique_of_eventuallyEq (hf ψ χ x x)
    ((((h (χ + ψ)).sub (h (χ - ψ))).add
      (((h (χ - Complex.I • ψ)).sub (h (χ + Complex.I • ψ))).mul_const Complex.I)).div_const 4)
  filter_upwards with n
  obtain ⟨A, hA⟩ := slice_linear (S n) x
  rw [← (S n).gram, inner_eq_sum_norm_sq_div_four]
  simp only [← hA, map_add, map_sub, map_smul, Complex.ofReal_pow]
  rfl

/-- Saturation forces the full trace, including its off-diagonal entries. -/
theorem trace (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    {a : H} (hp : PureWithQubit b Φ a) : CompleteTrace b Φ := by
  have h (v : H) : HasSum (fun i => ((Φ v v (b i) (b i)).re : ℂ)) ((‖v‖ ^ 2 : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr (weight_tendsto b hf hp v)
  intro ψ χ
  have ht := (((h (χ + ψ)).sub (h (χ - ψ))).add
    (((h (χ - Complex.I • ψ)).sub (h (χ + Complex.I • ψ))).mul_right Complex.I)).div_const 4
  simp only [polarize hf ψ χ, inner_eq_sum_norm_sq_div_four]
  simp only [Complex.ofReal_pow] at ht
  exact ht

/-- One matrix element's Cauchy-Schwarz deficit is bounded by the
total shortfall in the squared Hilbert-Schmidt norm. -/
theorem deficit_le (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    (ψ a : H) {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    (Φ ψ ψ (b i) (b i)).re * (Φ a a (b j) (b j)).re - ‖Φ ψ a (b i) (b j)‖ ^ 2 ≤
      (‖ψ‖ ^ 2 + ‖a‖ ^ 2) ^ 2 - qubitPurity b Φ ψ a s := by
  have hm : (weight b Φ ψ s + weight b Φ a s) ^ 2 ≤ (‖ψ‖ ^ 2 + ‖a‖ ^ 2) ^ 2 := by
    apply (sq_le_sq₀ (add_nonneg (weight_bounds b hf ψ s).1 (weight_bounds b hf a s).1)
      (by positivity)).mpr
    exact add_le_add (weight_bounds b hf ψ s).2 (weight_bounds b hf a s).2
  refine le_trans (b := weight b Φ ψ s * weight b Φ a s - blockSquare b Φ ψ a s) ?_ ?_
  · unfold weight blockSquare
    simp only [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    exact le_trans (Finset.single_le_sum (s := s) (a := j)
      (fun k _ => sub_nonneg.mpr (cauchy hf ψ a (b i) (b k))) hj)
      (Finset.single_le_sum (a := i)
        (fun k _ => Finset.sum_nonneg fun l _ =>
          sub_nonneg.mpr (cauchy hf ψ a (b k) (b l))) hi)
  · unfold qubitPurity
    linarith only [hm, block_le b hf ψ ψ s, block_le b hf a ψ s, block_le b hf a a s]

private theorem saturated (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    {a : H} (hp : PureWithQubit b Φ a) (ψ : H) (i j : ι) :
    ‖Φ ψ a (b i) (b j)‖ ^ 2 = (Φ ψ ψ (b i) (b i)).re * (Φ a a (b j) (b j)).re := by
  classical
  apply le_antisymm (cauchy hf _ _ _ _)
  apply sub_nonpos.mp
  have h := (hp ψ).const_sub ((‖ψ‖ ^ 2 + ‖a‖ ^ 2) ^ 2)
  rw [sub_self] at h
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop ({i, j} : Finset ι)] with s hs
  exact deficit_le b hf ψ a (hs (by simp : i ∈ ({i, j} : Finset ι)))
    (hs (by simp : j ∈ ({i, j} : Finset ι)))

private theorem anchor_bound {I : Type} [Fintype I] (T : Emission H K I)
    (ψ a : H) (y : K) (s : Finset ι) :
    (∑ i ∈ s, ‖T.radiation ψ a (b i) y‖ ^ 2) ≤
      ‖T.projected (direction (T.slice a y)) ψ‖ ^ 2 * ‖T.slice a y‖ ^ 2 := by
  have he (i : ι) : ‖T.radiation ψ a (b i) y‖ ^ 2 =
      ‖⟪b i, T.projected (direction (T.slice a y)) ψ⟫_ℂ‖ ^ 2 * ‖T.slice a y‖ ^ 2 := by
    rw [← T.gram, ← T.project_slice]
    conv_lhs => rw [← norm_smul_direction (T.slice a y), inner_smul_left,
      Complex.conj_ofReal, norm_mul, Complex.norm_of_nonneg (norm_nonneg _), mul_pow, mul_comm]
  simp_rw [he]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (b.orthonormal.sum_inner_products_le _) (sq_nonneg _)

/-- A single anchor a is enough. The direction is determined by observing
one output mode with nonzero probability on a. -/
theorem common (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    {a : H} (ha : a ≠ 0) (hp : PureWithQubit b Φ a) : CommonRay L S := by
  have hex : ∃ j, 0 < (Φ a a (b j) (b j)).re := by
    by_contra! hn
    have hh : ‖a‖ ^ 2 ≤ 0 := le_of_tendsto (weight_tendsto b hf hp a)
      (.of_forall fun s => Finset.sum_nonpos fun i _ => hn i)
    exact (not_le.mpr (pow_pos (norm_pos_iff.mpr ha) 2)) hh
  obtain ⟨j, hj⟩ := hex
  let u (n : α) := direction ((S n).slice a (b j))
  have hu (n : α) : ‖u n‖ = 1 := unit_direction _
  refine ⟨u, hu, fun ψ => ?_⟩
  let p := (Φ a a (b j) (b j)).re
  let q (n : α) := ‖(S n).slice a (b j)‖ ^ 2
  have hq : Tendsto q L (𝓝 p) := diag_limit hf a (b j)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards with n
    rw [← (S n).projection_error (hu n)]
    exact hr.trans_le ((S n).mismatch_nonneg _ _ _)
  · intro ε hε
    obtain ⟨s, hs⟩ := ((weight_tendsto b hf hp ψ).eventually_const_lt
      (sub_lt_self _ hε)).exists
    have hsum : Tendsto (fun n => ∑ i ∈ s, ‖(S n).radiation ψ a (b i) (b j)‖ ^ 2)
        L (𝓝 (weight b Φ ψ s * p)) := by
      unfold weight
      rw [Finset.sum_mul]
      exact tendsto_finsetSum _ fun i _ => by
        rw [← saturated b hf hp ψ i j]
        exact (hf ψ a (b i) (b j)).norm.pow 2
    have hh := hsum.div hq hj.ne'
    rw [mul_div_cancel_right₀ _ hj.ne'] at hh
    filter_upwards [hh.eventually_const_lt hs, hq.eventually_const_lt hj] with n hn hpos
    exact sub_lt_comm.mp (hn.trans_le ((div_le_iff₀ hpos).mpr
      (anchor_bound b (S n) ψ a (b j) s)))

end Purity
end
end FromAxioms.EvaporationRecords
