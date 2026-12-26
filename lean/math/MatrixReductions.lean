import math.Irreducible

/-!
# Partial traces and spectral facts for finite matrices

Partial traces over either factor of a product, traces of functions of a Hermitian
matrix, isometries between coordinate spaces, and the energy of a unit vector above
an eigenvector with a gap.

Adapted from QICLean, Apache License 2.0. See `licenses/NOTICE` for the source files and the changes.
-/

section

open scoped Matrix BigOperators ComplexOrder Kronecker Matrix.Norms.Frobenius MatrixOrder

namespace Matrix

open scoped Matrix.Norms.L2Operator InnerProductSpace

/-- Vectorwise bounds give a bound on the L² operator norm of a matrix. -/
theorem l2_opNorm_le_of_forall {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ v : n → ℂ, ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ v)‖ ≤
      r * ‖(EuclideanSpace.equiv n ℂ).symm v‖) :
    ‖A‖ ≤ r := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun x ↦ ?_
  exact h x.ofLp

end Matrix

end

section

open scoped Matrix BigOperators

section PureStateExpectation

section

open Complex Matrix
open scoped InnerProductSpace

namespace Matrix

/-- An expectation is the trace against the pure-state matrix. -/
theorem inner_toEuclideanLin_eq_trace {m : Type*} [Fintype m] [DecidableEq m]
    (Y : Matrix m m ℂ) (ψ : EuclideanSpace ℂ m) :
    ⟪ψ, toEuclideanLin Y ψ⟫_ℂ = (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) * Y).trace := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec, dotProduct, trace,
    diag, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [star_def]
  ring

/-- Matrices with the same trace pairing against every matrix are equal. -/
theorem eq_of_forall_trace_mul_eq {m : Type*} [Fintype m] {M N : Matrix m m ℂ}
    (h : ∀ A : Matrix m m ℂ, (M * A).trace = (N * A).trace) : M = N := by
  classical
  ext i j
  have hM : ∀ Y : Matrix m m ℂ, (Y * single j i (1 : ℂ)).trace = Y i j := fun Y ↦ by
    simp [trace, Matrix.mul_apply, single_apply, ite_and, Finset.sum_ite_eq]
  rw [← hM M, ← hM N, h]

end Matrix

end

end PureStateExpectation

end

section

open scoped Matrix ComplexOrder Kronecker
open Matrix Finset BigOperators

namespace Matrix

variable {d d' : ℕ}

section GeneralRight

variable {α β : Type*} [Fintype β]

/-- **Partial trace over the second factor** of a product index `α × β`.

For a matrix `X` indexed by `α × β`, this produces the `α × α` matrix

  `(partialTraceRight X) i j = ∑ k : β, X (i, k) (j, k)`. -/
noncomputable def partialTraceRight (X : Matrix (α × β) (α × β) ℂ) :
    Matrix α α ℂ :=
  fun i j => ∑ k : β, X (i, k) (j, k)

@[simp]
theorem partialTraceRight_apply (X : Matrix (α × β) (α × β) ℂ) (i j : α) :
    partialTraceRight X i j = ∑ k : β, X (i, k) (j, k) := rfl

/-- The partial trace over the second factor preserves Hermiticity. -/
theorem partialTraceRight_isHermitian {X : Matrix (α × β) (α × β) ℂ}
    (hX : X.IsHermitian) : (partialTraceRight X).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [partialTraceRight_apply, star_sum]
  exact Finset.sum_congr rfl fun k _ => hX.apply (i, k) (j, k)

/-- The partial trace over the second factor preserves positive semidefiniteness.
The reduced state is a sum of submatrices of `X`, one per traced-out index. -/
theorem PosSemidef.partialTraceRight [Finite α] {X : Matrix (α × β) (α × β) ℂ}
    (hX : X.PosSemidef) : (Matrix.partialTraceRight X).PosSemidef := by
  cases nonempty_fintype α
  have h_eq : (Matrix.partialTraceRight X : Matrix α α ℂ)
      = ∑ k : β, X.submatrix (fun a => (a, k)) (fun a => (a, k)) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.submatrix_apply]
    rfl
  rw [h_eq]
  exact Matrix.posSemidef_sum _ fun _ _ => hX.submatrix _

/-- The trace is invariant under the partial trace over the second factor. -/
theorem trace_partialTraceRight [Fintype α] (X : Matrix (α × β) (α × β) ℂ) :
    (partialTraceRight X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceRight_apply]
  rw [Fintype.sum_prod_type]

end GeneralRight

section GeneralLeft

variable {α β : Type*} [Fintype α]

/-- **Partial trace over the first factor** of a product index `α × β`.

For a matrix `X` indexed by `α × β`, this produces the `β × β` matrix

  `(partialTraceLeft X) i j = ∑ k : α, X (k, i) (k, j)`.

This is also the `(XB)` marginal used in arXiv:1606.00608, Appendix D.2,
lines 2225--2229. -/
noncomputable def partialTraceLeft (X : Matrix (α × β) (α × β) ℂ) :
    Matrix β β ℂ :=
  fun i j => ∑ k : α, X (k, i) (k, j)

@[simp]
theorem partialTraceLeft_apply (X : Matrix (α × β) (α × β) ℂ) (i j : β) :
    partialTraceLeft X i j = ∑ k : α, X (k, i) (k, j) := rfl

/-- The left partial trace is adjoint to tensoring with the identity under the
bilinear trace pairing:
$\operatorname{tr}(\operatorname{tr}_\alpha(Y)X)
=\operatorname{tr}(Y(1_\alpha\otimes X))$. -/
theorem trace_partialTraceLeft_mul [Fintype β] [DecidableEq α]
    (X : Matrix β β ℂ) (Y : Matrix (α × β) (α × β) ℂ) :
    Matrix.trace (Matrix.partialTraceLeft Y * X) =
      Matrix.trace (Y * ((1 : Matrix α α ℂ) ⊗ₖ X)) := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.partialTraceLeft_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [Finset.sum_mul]
  simp_rw [Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc
    (∑ x : β, ∑ y : β, ∑ i : α, Y (i, x) (i, y) * X y x) =
        ∑ x : β, ∑ i : α, ∑ y : β, Y (i, x) (i, y) * X y x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = ∑ i : α, ∑ x : β, ∑ y : β, Y (i, x) (i, y) * X y x := by
      rw [Finset.sum_comm]

/-- The partial trace over the first factor preserves Hermiticity. -/
theorem partialTraceLeft_isHermitian {X : Matrix (α × β) (α × β) ℂ}
    (hX : X.IsHermitian) : (partialTraceLeft X).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [partialTraceLeft_apply, star_sum]
  exact Finset.sum_congr rfl fun k _ => hX.apply (k, i) (k, j)

/-- The partial trace over the first factor preserves positive semidefiniteness.
The reduced state is a sum of submatrices of `X`, one per traced-out index. -/
theorem PosSemidef.partialTraceLeft [Finite β] {X : Matrix (α × β) (α × β) ℂ}
    (hX : X.PosSemidef) : (Matrix.partialTraceLeft X).PosSemidef := by
  cases nonempty_fintype β
  have h_eq : (Matrix.partialTraceLeft X : Matrix β β ℂ)
      = ∑ k : α, X.submatrix (fun b => (k, b)) (fun b => (k, b)) := by
    ext i j
    simp only [partialTraceLeft_apply, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [h_eq]
  exact Matrix.posSemidef_sum _ fun _ _ => hX.submatrix _

end GeneralLeft

/-- The trace is invariant under reindexing a matrix by an equivalence of its
index type. -/
theorem trace_submatrix_equiv {n m R : Type*} [Fintype n] [Fintype m]
    [AddCommMonoid R] (e : m ≃ n) (M : Matrix n n R) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp fun j => M j j

end Matrix

end

section

section MatrixUnitaryBetween

namespace Matrix

variable {m n o : Type*}

/-- A rectangular complex matrix is an isometry when its adjoint is a left inverse. -/
def IsIsometry [Fintype m] [DecidableEq n] (A : Matrix m n ℂ) : Prop :=
  Aᴴ * A = 1

/-- The basis inclusion along an injection `e : κ ↪ ι`: the matrix sending the basis vector of
`k` to the basis vector of `e k`. -/
def basisInclusion {ι κ : Type*} [DecidableEq ι] (e : κ ↪ ι) : Matrix ι κ ℂ :=
  (1 : Matrix ι ι ℂ).submatrix id e

/-- A basis inclusion is an isometry. -/
theorem basisInclusion_isIsometry {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (e : κ ↪ ι) : (basisInclusion e).IsIsometry := by
  ext a b
  simp [basisInclusion, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]

variable [Fintype m] [DecidableEq m]

end Matrix

end MatrixUnitaryBetween

end

section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Covariance of the continuous functional calculus under unitary
conjugation.** For a Hermitian matrix $A$, a real function $f$, and a unitary
$U$, the continuous functional calculus satisfies
$f(U A U^\dagger) = U\,f(A)\,U^\dagger$.

This is the matrix instance of the general fact that the continuous functional
calculus commutes with the continuous star-algebra automorphism
$x \mapsto U x U^\dagger$ (`Unitary.conjStarAlgAut`). -/
theorem cfc_conj_unitary {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (U : unitary (Matrix n n ℂ)) :
    cfc f ((U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ))
      = (U : Matrix n n ℂ) * cfc f A * star (U : Matrix n n ℂ) := by
  set φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U with hφ
  have hcont : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum |>.continuousOn f
  have hcontφ : Continuous φ :=
    LinearMap.continuous_of_finiteDimensional ((φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
  have hsa : IsSelfAdjoint A := hA
  have happ : ∀ x, φ x = (U : Matrix n n ℂ) * x * star (U : Matrix n n ℂ) :=
    fun x => Unitary.conjStarAlgAut_apply U x
  have hsa' : IsSelfAdjoint (φ A) := by rw [happ]; exact hsa.conjugate (U : Matrix n n ℂ)
  have hconj := StarAlgHomClass.map_cfc φ f A hcont hcontφ hsa hsa'
  rw [happ, happ] at hconj
  exact hconj.symm

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real spectrum of a real-valued diagonal matrix is the range of its diagonal. -/
private lemma spectrum_real_ofReal_diagonal (g : n → ℝ) :
    spectrum ℝ (diagonal (fun i => (g i : ℂ))) = Set.range g := by
  ext x
  rw [← spectrum.algebraMap_mem_iff (S := ℂ), Complex.coe_algebraMap, spectrum_diagonal]
  simp only [Set.mem_range, Complex.ofReal_inj]

/-- Membership of a diagonal entry in the real spectrum of the diagonal matrix. -/
private lemma mem_spectrum_real_ofReal_diagonal (g : n → ℝ) (i : n) :
    g i ∈ spectrum ℝ (diagonal (fun i => (g i : ℂ))) :=
  (spectrum_real_ofReal_diagonal g).symm ▸ ⟨i, rfl⟩

/-- The star-algebra homomorphism
`C(spectrum ℝ (diagonal (g·)), ℝ) →⋆ₐ[ℝ] Matrix n n ℂ` that evaluates a function
along the diagonal entries. It coincides with `cfcHom` of the
diagonal matrix by uniqueness, which is the content of `cfc_diagonal`. -/
private noncomputable def diagonalCfcAux (g : n → ℝ) :
    C(spectrum ℝ (diagonal (fun i => (g i : ℂ))), ℝ) →⋆ₐ[ℝ] Matrix n n ℂ where
  toFun p := diagonal fun i => ((p ⟨g i, mem_spectrum_real_ofReal_diagonal g i⟩ : ℝ) : ℂ)
  map_zero' := by simp only [FunLike.coe_zero, Pi.zero_apply, Complex.ofReal_zero,
    diagonal_zero]
  map_one' := by
    simp only [FunLike.coe_one, Pi.one_apply, Complex.ofReal_one, diagonal_one]
  map_mul' p q := by
    simp only [FunLike.coe_mul, Pi.mul_apply, Complex.ofReal_mul, diagonal_mul_diagonal]
  map_add' p q := by
    simp only [FunLike.coe_add, Pi.add_apply, Complex.ofReal_add, diagonal_add]
  commutes' r := by
    change diagonal (fun _ => ((r : ℝ) : ℂ)) = algebraMap ℝ (Matrix n n ℂ) r
    rw [Matrix.algebraMap_eq_diagonal]
    rfl
  map_star' p := by
    show diagonal (fun i => (((star p) ⟨g i, _⟩ : ℝ) : ℂ))
      = star (diagonal (fun i => ((p ⟨g i, _⟩ : ℝ) : ℂ)))
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; ext i
    simp only [Pi.star_apply, RCLike.star_def, star_trivial, Complex.conj_ofReal]

/-- **Continuous functional calculus of a real-valued diagonal matrix.** For a
real-valued diagonal `diagonal (fun i => (g i : ℂ))` and a function `f` continuous on the
range of the entries, the calculus acts entrywise:
`cfc f (diagonal (g·)) = diagonal (fun i => (f (g i) : ℂ))`. -/
theorem cfc_diagonal (g : n → ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.range g) := by cfc_cont_tac) :
    cfc f (diagonal (fun i => (g i : ℂ)))
      = diagonal (fun i => (f (g i) : ℂ)) := by
  set D : Matrix n n ℂ := diagonal (fun i => (g i : ℂ)) with hD
  have hsa : IsSelfAdjoint D := by
    rw [isSelfAdjoint_iff, hD, star_eq_conjTranspose, diagonal_conjTranspose]
    simp [Complex.conj_ofReal]
  have hfspec : ContinuousOn f (spectrum ℝ D) := by
    rw [hD, spectrum_real_ofReal_diagonal]; exact hf
  -- The hand-built map agrees with `cfcHom` by uniqueness.
  have hfindim : FiniteDimensional ℝ C(spectrum ℝ D, ℝ) :=
    FiniteDimensional.of_injective (FunLike.coeLinearMap ℝ C(spectrum ℝ D, ℝ))
      DFunLike.coe_injective
  have hcont : Continuous (diagonalCfcAux g) := by
    have : Continuous ((diagonalCfcAux g).toLinearMap) :=
      LinearMap.continuous_of_finiteDimensional _
    exact this
  have hid : diagonalCfcAux g ((ContinuousMap.id ℝ).restrict (spectrum ℝ D)) = D := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · change diagonal (fun k => (g k : ℂ)) i i = D i i
      rw [diagonal_apply_eq, hD, diagonal_apply_eq]
    · change diagonal (fun k => (g k : ℂ)) i j = D i j
      rw [diagonal_apply_ne _ hij, hD, diagonal_apply_ne _ hij]
  have hHom := cfcHom_eq_of_continuous_of_map_id (a := D) hsa (diagonalCfcAux g) hcont hid
  rw [cfc_apply f D hsa hfspec, hHom]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · change diagonal (fun k => (f (g k) : ℂ)) i i = diagonal (fun k => (f (g k) : ℂ)) i i
    rfl
  · change diagonal (fun k => (f (g k) : ℂ)) i j = diagonal (fun k => (f (g k) : ℂ)) i j
    rfl

end Diagonal

end Matrix

end

section

section TraceCFC

namespace Matrix
namespace IsHermitian

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The trace of `hA.cfc f` is the sum of `f` over the eigenvalues of `A`.

This is the standard calculation
`trace (U * diagonal (f ∘ λ) * U†) = ∑ i, f (λ i)` obtained from the spectral
theorem and `trace_mul_cycle`. -/
theorem trace_cfc_eq_sum {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Matrix.trace (hA.cfc f) = ∑ i, ((f (hA.eigenvalues i) : ℝ) : 𝕜) := by
  rw [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  simp [Function.comp_apply]

/-- The real part of the trace of `hA.cfc f` is the sum of `f` over the
eigenvalues of `A`. -/
theorem trace_cfc_eq_sum_re {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    RCLike.re (Matrix.trace (hA.cfc f)) = ∑ i, f (hA.eigenvalues i) := by
  rw [trace_cfc_eq_sum hA f]
  simp [RCLike.ofReal_re]

/-- The real part of the trace of the continuous functional calculus `cfc f P`
is the sum of `f` over the eigenvalues of `P`. -/
theorem re_trace_cfc {P : Matrix n n ℂ} (hP : P.IsHermitian) (f : ℝ → ℝ) :
    (cfc f P).trace.re = ∑ i, f (hP.eigenvalues i) := by
  rw [hP.cfc_eq]
  exact hP.trace_cfc_eq_sum_re f

end IsHermitian
end Matrix

end TraceCFC

section MatrixCFCIntegral

open MeasureTheory Matrix Unitary
open scoped Matrix

noncomputable section

attribute [local instance] Matrix.instL2OpNormedAddCommGroup
attribute [local instance] Matrix.instL2OpNormedRing
attribute [local instance] Matrix.instL2OpNormedAlgebra

end

end MatrixCFCIntegral

end

section

open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace Matrix

/-- A matrix with `Lᴴ L = 1` has operator norm at most one. -/
theorem l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {L : Matrix m n ℂ} (h : Lᴴ * L = 1) : ‖L‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  have h2 : ‖L‖ * ‖L‖ ≤ 1 := by rw [← Matrix.l2_opNorm_conjTranspose_mul_self, h]; exact h1
  nlinarith [norm_nonneg L]

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

end Matrix

end

section

section MatrixToEuclideanRankOne

open scoped InnerProductSpace

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The rank-one matrix `|Ω⟩⟨Ω|` acts by `ψ ↦ ⟨Ω, ψ⟩ Ω`. -/
theorem toEuclideanLin_vecMulVec_star_self_apply (Ω ψ : EuclideanSpace ℂ n) :
    toEuclideanLin (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ψ = ⟪Ω, ψ⟫_ℂ • Ω := by
  rw [← InnerProductSpace.symm_toEuclideanLin_rankOne, LinearEquiv.apply_symm_apply]
  exact InnerProductSpace.rankOne_apply Ω Ω ψ

end Matrix

end MatrixToEuclideanRankOne

end

section

open scoped Kronecker Matrix.Norms.L2Operator

namespace Matrix

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- An operator acts on a single tensor factor: it is `A ⊗ 1` or `1 ⊗ A`. -/
def IsOneSided (X : Matrix (α × β) (α × β) ℂ) : Prop :=
  (∃ A : Matrix α α ℂ, X = A ⊗ₖ (1 : Matrix β β ℂ)) ∨
    ∃ A : Matrix β β ℂ, X = (1 : Matrix α α ℂ) ⊗ₖ A

/-- An operator is a sum of at most `N` products `c_a ⊗ d_a` with
`‖c_a‖ ‖d_a‖ ≤ c₀`. For a term supported on sites of total dimension `d` this holds
with `N = d²`, through matrix units on the portion of the support in the first factor.
Area-law manuscript, `02-initial.tex`, lines 126–133. -/
def HasProductDecomposition (X : Matrix (α × β) (α × β) ℂ) (c₀ : ℝ) (N : ℕ) : Prop :=
  ∃ (M : ℕ) (c : Fin M → Matrix α α ℂ) (d : Fin M → Matrix β β ℂ),
    M ≤ N ∧ X = ∑ a, c a ⊗ₖ d a ∧ ∀ a, ‖c a‖ * ‖d a‖ ≤ c₀

end Matrix

end

section

section L2Reindex

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Simultaneously relabelling the rows and columns through an equivalence
does not increase the `L²` operator norm. -/
theorem Matrix.l2_opNorm_reindex_le_equiv
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m ℂ) :
    ‖Matrix.reindex e e A‖ ≤ ‖A‖ := by
  classical
  apply Matrix.l2_opNorm_le_of_forall (norm_nonneg A)
  intro v
  let w : m → ℂ := fun i ↦ v (e i)
  have hmul : Matrix.reindex e e A *ᵥ v =
      fun j ↦ (A *ᵥ w) (e.symm j) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, w]
    rw [← e.sum_comp]
    simp
  have hnorm_reindex (u : m → ℂ) :
      ‖(EuclideanSpace.equiv n ℂ).symm (fun j ↦ u (e.symm j))‖ =
        ‖(EuclideanSpace.equiv m ℂ).symm u‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simpa using (e.sum_comp (fun j ↦ ‖u (e.symm j)‖ ^ 2)).symm
  have hw_norm : ‖(EuclideanSpace.equiv m ℂ).symm w‖ =
      ‖(EuclideanSpace.equiv n ℂ).symm v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simpa [w] using (e.sum_comp (fun j ↦ ‖v j‖ ^ 2))
  rw [hmul, hnorm_reindex, ← hw_norm]
  exact A.l2_opNorm_mulVec ((EuclideanSpace.equiv m ℂ).symm w)

/-- Simultaneously relabelling the rows and columns through an equivalence
preserves the `L²` operator norm. -/
theorem Matrix.l2_opNorm_reindex_equiv
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m ℂ) :
    ‖Matrix.reindex e e A‖ = ‖A‖ := by
  apply le_antisymm (Matrix.l2_opNorm_reindex_le_equiv e A)
  have hback := Matrix.l2_opNorm_reindex_le_equiv e.symm (Matrix.reindex e e A)
  simpa [Matrix.reindex_apply] using hback

end L2Reindex

end

section

open scoped Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The right partial trace is adjoint to tensoring with the identity on the
right: `tr (tr_β(Y) X) = tr (Y (X ⊗ 1))`. -/
theorem trace_partialTraceRight_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (X : Matrix α α ℂ) (Y : Matrix (α × β) (α × β) ℂ) :
    (partialTraceRight Y * X).trace = (Y * (X ⊗ₖ (1 : Matrix β β ℂ))).trace := by
  simp only [trace, diag, Matrix.mul_apply, partialTraceRight_apply, kroneckerMap_apply,
    Matrix.one_apply,
    Fintype.sum_prod_type, Finset.sum_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

end Matrix

end

end

section

section MatrixSpectralDecomp

section CommutingHermitian

open Module.End

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A finite family of pairwise commuting Hermitian matrices is diagonal in a common
orthonormal basis. The labels of the real diagonals need not be distinct. -/
theorem exists_unitary_diagonal_of_pairwise_commute {ι : Type*} [Finite ι]
    (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    (hAB : ∀ i j, Commute (A i) (A j)) :
    ∃ (U : Matrix n n ℂ) (c : ι → n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i, A i = U * diagonal (fun j ↦ (c i j : ℂ)) * Uᴴ := by
  classical
  let T (i : ι) := toEuclideanLin (A i)
  have hT (i : ι) : (T i).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (hA i)
  have hcomm : Pairwise (fun i j ↦ Commute (T i) (T j)) := by
    intro i j _
    change T i * T j = T j * T i
    ext v k
    simp [T, toLpLin_apply, mulVec_mulVec, (hAB i j).eq]
  let V (c : ι → ℂ) : Submodule ℂ (EuclideanSpace ℂ n) := ⨅ i, eigenspace (T i) (c i)
  have hint : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT hcomm
  have hint' := (DirectSum.isInternal_ne_bot_iff (A := V)).mpr hint
  have hfin : Set.Finite {c : ι → ℂ | V c ≠ ⊥} := by
    apply (Set.Finite.pi' (fun i ↦ Module.End.finite_hasEigenvalue (T i))).subset
    intro c hc i
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    exact hasEigenvalue_of_hasEigenvector
      ⟨(Submodule.mem_iInf (fun j ↦ eigenspace (T j) (c j))).mp hv i, hv0⟩
  let : Fintype {c : ι → ℂ // V c ≠ ⊥} := hfin.fintype
  have hortho := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT).comp
    (Subtype.val_injective (p := fun c ↦ V c ≠ ⊥))
  have hn : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  set b₀ := hint'.subordinateOrthonormalBasis hn hortho
  set e := Fintype.equivFin n
  set b := b₀.reindex e.symm
  let idx (j : n) := hint'.subordinateOrthonormalBasisIndex hn (e j) hortho
  have hmem (j : n) : b j ∈ V (idx j) := by
    simpa [b, idx] using hint'.subordinateOrthonormalBasis_subordinate hn (e j) hortho
  have hev (i : ι) (j : n) : b j ∈ eigenspace (T i) ((idx j).val i) :=
    (Submodule.mem_iInf (fun k ↦ eigenspace (T k) ((idx j).val k))).mp (hmem j) i
  have hreal (i : ι) (j : n) : (((idx j).val i).re : ℂ) = (idx j).val i := by
    have h := (hT i).conj_eigenvalue_eq_self
      (hasEigenvalue_of_hasEigenvector ⟨hev i j, b.orthonormal.ne_zero j⟩)
    exact Complex.conj_eq_iff_re.mp h
  set U := (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b.toBasis
  have hUu := (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b
  rw [mem_unitaryGroup_iff'] at hUu
  have hUu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hUu
  have hU : ∀ i j, U i j = b j i := fun i j ↦ by
    simp [U, Module.Basis.toMatrix_apply]
  -- The matrix of a common eigenbasis intertwines each matrix with its diagonal form.
  have hcol : ∀ (T : Matrix n n ℂ) (c : n → ℂ), (∀ j, toEuclideanLin T (b j) = c j • b j) →
      T = U * diagonal c * Uᴴ := by
    intro T c hT
    have hTU : T * U = U * diagonal c := by
      ext i j
      have h := congrArg (fun v : EuclideanSpace ℂ n ↦ v i) (hT j)
      simp only [toLpLin_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply, mulVec,
        dotProduct] at h
      rw [mul_diagonal, Matrix.mul_apply, hU]
      simp only [hU]
      rw [h, mul_comm]
    calc T = T * (U * Uᴴ) := by rw [hUu', Matrix.mul_one]
      _ = U * diagonal c * Uᴴ := by rw [← Matrix.mul_assoc, hTU]
  refine ⟨U, fun i j ↦ ((idx j).val i).re, hUu, hUu', fun i ↦ hcol (A i) _ fun j ↦ ?_⟩
  rw [hreal]
  exact mem_eigenspace_iff.mp (hev i j)

/-- Two commuting Hermitian matrices have a common orthonormal eigenbasis. -/
theorem exists_unitary_diagonal_of_commute {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAB : A * B = B * A) :
    ∃ (U : Matrix n n ℂ) (a b : n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * diagonal (fun i ↦ (a i : ℂ)) * Uᴴ ∧ B = U * diagonal (fun i ↦ (b i : ℂ)) * Uᴴ := by
  let F : Bool → Matrix n n ℂ := fun b ↦ if b then B else A
  have hF (b : Bool) : (F b).IsHermitian := by
    cases b
    · exact hA
    · exact hB
  have hcomm (i j : Bool) : Commute (F i) (F j) := by
    cases i <;> cases j
    · exact Commute.refl _
    · exact hAB
    · exact hAB.symm
    · exact Commute.refl _
  obtain ⟨U, c, hU, hU', hdiag⟩ := exists_unitary_diagonal_of_pairwise_commute F hF hcomm
  exact ⟨U, c false, c true, hU, hU', hdiag false, hdiag true⟩

end Matrix

end CommutingHermitian

end MatrixSpectralDecomp

end

section

open Complex
open scoped InnerProductSpace ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The quadratic form of the gap defect `H - E₀ I - Δ (I - |Ω⟩⟨Ω|)`. -/
theorem re_inner_toEuclideanLin_gap (H : Matrix n n ℂ) (E₀ Δ : ℝ)
    (Ω ψ : EuclideanSpace ℂ n) :
    (⟪ψ, toEuclideanLin (H - (E₀ : ℂ) • 1 -
        (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))) ψ⟫_ℂ).re =
      (⟪ψ, toEuclideanLin H ψ⟫_ℂ).re - E₀ * ‖ψ‖ ^ 2 -
        Δ * (‖ψ‖ ^ 2 - ‖⟪Ω, ψ⟫_ℂ‖ ^ 2) := by
  have hP : ⟪Ω, ψ⟫_ℂ * ⟪ψ, Ω⟫_ℂ = ((‖⟪Ω, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm ψ Ω, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toLpLin_one,
    LinearMap.id_apply, toEuclideanLin_vecMulVec_star_self_apply, inner_sub_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hP, Complex.sub_re, Complex.re_ofReal_mul]
  simp [← Complex.ofReal_pow]

omit [Fintype n] in
/-- The gap defect `H - E₀ I - Δ (I - |Ω⟩⟨Ω|)` of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.gap {H : Matrix n n ℂ} (hH : H.IsHermitian) (E₀ Δ : ℝ)
    (Ω : EuclideanSpace ℂ n) :
    (H - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).IsHermitian := by
  have hr (r : ℝ) : IsSelfAdjoint (r : ℂ) := Complex.conj_ofReal r
  exact (hH.sub (isHermitian_one.smul (hr E₀))).sub
    ((isHermitian_one.sub (by rw [IsHermitian, conjTranspose_vecMulVec, star_star])).smul (hr Δ))

/-- The operator gap inequality `H - E₀ I - Δ (I - |Ω⟩⟨Ω|) ≥ 0` gives the quadratic-form
gap inequality at every vector `ψ`, not only at vectors orthogonal to `Ω`.

Two-dimensional area-law manuscript (September 24, 2026), `thm:area`,
`00-introduction.tex`, lines 44–47; Polynomial-PEPS manuscript (September 24, 2026),
`eq:global-gap`, `00-introduction.tex`, lines 47–50. -/
theorem PosSemidef.gap_le {H : Matrix n n ℂ} {E₀ Δ : ℝ} {Ω : EuclideanSpace ℂ n}
    (hgap : (H - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    (ψ : EuclideanSpace ℂ n) :
    Δ * (‖ψ‖ ^ 2 - ‖⟪Ω, ψ⟫_ℂ‖ ^ 2) ≤ (⟪ψ, toEuclideanLin H ψ⟫_ℂ).re - E₀ * ‖ψ‖ ^ 2 := by
  have h := (isPositive_toEuclideanLin_iff.mpr hgap).re_inner_nonneg_right ψ
  rw [RCLike.re_to_complex, re_inner_toEuclideanLin_gap] at h
  linarith

end Matrix

end
