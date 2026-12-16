import FromAxioms.StateCount
import FromAxioms.Composite
import FromAxioms.Universal
import FromAxioms.Qubit

/-!
# Quantum theory meets the cone form of local tomography and the subspace conditions

Step 3 of the page counts the numbers `K N` that fix a state of `N` levels. The count in
`StateCount` works with cones of weighted preparations. It asks for two things.

* `StateCount.LocalTables`: local tomography (local tomography) together with product preparations.
  A real linear map from the span of the states of the pair into the tensor product of the
  spans of the parts is one to one on the weighted states, and independent preparations of
  the parts are a state of the pair whose image is the product. `StateCount` also names
  the two parts apart, as `LocalTomography` and `ProductPreparations`.
* `StateCount.ProperFace`: the subspace conditions. The states of `N` levels sit inside the states of `N + 1`
  levels as the zero face of one effect, and that effect is positive on some state.

`Composite` checks local tomography for quantum theory in matrix form (`local_tomography_complex`),
and `Universal` checks the subspace conditions for normalized states (`never_last_iff_padLast`). This file builds
the cone-form instances for `N`-level complex quantum theory itself.

* `quantumSystem N`: the weighted preparations are the positive semidefinite `N × N` complex
  matrices. The normalized states are the ones of trace one; weights scale the trace.
* `span_states`: these matrices span exactly the Hermitian matrices, so `count_eq`:
  the count is `N ^ 2`.
* `quantumTables a b`: the Kronecker product, with the levels of the pair numbered
  `0, ..., a b - 1`, gives `LocalTables` for `a` and `b` levels inside `a b` levels. The table
  of a matrix of the pair is its expansion in Kronecker products of Hermitian matrices of the
  parts. That this table is read off from separate measurements on the parts, the numbers
  `trace (ρ (E ⊗ F))`, is the matrix form `Composite.local_tomography_complex`; it is not
  restated here. `quantum_meets_parts` gives the same table as `LocalTomography` with
  `ProductPreparations`. The step
  that needs complex numbers is `kron_onto`: products of local Hermitian matrices span the
  Hermitian matrices of the pair. It splits each complex matrix into two Hermitian parts
  (`Composite.hermitian_decomposition`).
* `quantumFace n`: padding with a zero row and column gives `ProperFace` for `n` levels inside
  `n + 1` levels. The effect reads the weight of the last level.
* `quantum_meets_count_hypotheses`, `quantum_power_law`: quantum theory meets both hypotheses
  of the count, so the count's law `K N = N ^ r` holds for it; `count_eq` then says `r = 2`.

* `qubitChart`: the weight chart of the qubit, total weight and the three ball coordinates,
  whose normalized states fill the solid unit ball `blochBall`. With it,
  `quantum_dimension_choices` applies `StateCount.dimension_choices` itself to quantum theory:
  the ball has dimension `3 = 2 ^ 2 - 1`.

Every hypothesis of the count holds for quantum theory; none fails. Over the real
numbers the analogue of `kron_onto` fails: two different states of two real bits agree on
every pair of separate measurements (`Composite.local_tomography_real_fails`).
-/

namespace FromAxioms.QuantumCone

open Set Submodule Matrix
open scoped TensorProduct Kronecker ComplexOrder
open FromAxioms.StateCount

noncomputable section

/-! ## The system of `N` levels -/

/-- Complex quantum theory with `N` levels, as a cone of weighted preparations: the positive
semidefinite `N × N` complex matrices, the zero matrix included. A matrix of trace `t` is a
normalized state given weight `t`. -/
abbrev quantumSystem (N : ℕ) : System.{0} where
  V := Matrix (Fin N) (Fin N) ℂ
  states := {ρ | ρ.PosSemidef}
  zero := PosSemidef.zero
  plus hx hy := hx.add hy
  scale hx _ ht := hx.smul ht

/-- A Hermitian matrix is a real combination of positive semidefinite matrices: by the
spectral theorem it is a sum of its eigenvalues times projections onto eigenvectors. -/
theorem hermitian_mem_span {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.IsHermitian) :
    X ∈ span ℝ (quantumSystem N).states := by
  set U : Matrix (Fin N) (Fin N) ℂ := (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hd : (diagonal (RCLike.ofReal ∘ hX.eigenvalues) : Matrix (Fin N) (Fin N) ℂ) =
      ∑ k, hX.eigenvalues k • diagonal (Pi.single k (1 : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.sum_apply, Pi.single_apply]
    · simp [Matrix.sum_apply, hij]
  have hX' : X = ∑ k, hX.eigenvalues k • (U * diagonal (Pi.single k (1 : ℂ)) * star U) := by
    conv_lhs => rw [hX.spectral_theorem, Unitary.conjStarAlgAut_apply, hd]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hX']
  refine sum_mem fun k _ => smul_mem _ _ (subset_span ?_)
  have hD : (diagonal (Pi.single k (1 : ℂ))).PosSemidef := by
    refine PosSemidef.diagonal fun i => ?_
    rw [Pi.single_apply]
    split_ifs <;> simp
  rw [star_eq_conjTranspose]
  exact hD.mul_mul_conjTranspose_same U

/-- **The span of the states is the Hermitian matrices.** -/
theorem mem_span_iff {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    X ∈ span ℝ (quantumSystem N).states ↔ X.IsHermitian := by
  refine ⟨fun h => ?_, hermitian_mem_span⟩
  have hle : span ℝ (quantumSystem N).states ≤
      selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) :=
    span_le.mpr fun Y (hY : Y.PosSemidef) => hY.isHermitian
  exact hle h

/-- The same fact as an equality of real subspaces. -/
theorem span_states (N : ℕ) :
    span ℝ (quantumSystem N).states = selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) :=
  le_antisymm (fun X h => (mem_span_iff X).mp h) fun X h => (mem_span_iff X).mpr h

/-- **The count of quantum theory is `N ^ 2`.** The weighted states of `N` levels span a real
space of dimension `N ^ 2`, the space of Hermitian `N × N` matrices. -/
theorem count_eq (N : ℕ) : (quantumSystem N).count = N ^ 2 := by
  rw [System.count, (LinearEquiv.ofEq _ _ (span_states N)).finrank_eq]
  exact Composite.hermitian_count N

/-- The count function of quantum theory, in the notation of `StateCount`. -/
theorem K_eq (N : ℕ) : K quantumSystem N = N ^ 2 := count_eq N

/-! ## local tomography and product preparations: the Kronecker product -/

/-- The Kronecker product of an `a`-level matrix and a `b`-level matrix, with the levels of
the pair `(i, j)` numbered `0, ..., a b - 1` by `finProdFinEquiv`. -/
def kr {a b : ℕ} (X : Matrix (Fin a) (Fin a) ℂ) (Y : Matrix (Fin b) (Fin b) ℂ) :
    Matrix (Fin (a * b)) (Fin (a * b)) ℂ :=
  (X ⊗ₖ Y).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem kr_isHermitian {a b : ℕ} {X : Matrix (Fin a) (Fin a) ℂ} {Y : Matrix (Fin b) (Fin b) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : (kr X Y).IsHermitian := by
  refine IsHermitian.submatrix ?_ _
  rw [IsHermitian, conjTranspose_kronecker, hX.eq, hY.eq]

/-- Independent preparations: the Kronecker product of two states is a state. -/
theorem kr_posSemidef {a b : ℕ} {X : Matrix (Fin a) (Fin a) ℂ} {Y : Matrix (Fin b) (Fin b) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : (kr X Y).PosSemidef :=
  (hX.kronecker hY).submatrix _

/-- The Kronecker product as a real bilinear map on the spans of the states. -/
def kronBil (a b : ℕ) : (quantumSystem a).Space →ₗ[ℝ] (quantumSystem b).Space →ₗ[ℝ]
    (quantumSystem (a * b)).Space :=
  LinearMap.mk₂ ℝ (fun x y => ⟨kr x.1 y.1, (mem_span_iff _).mpr
      (kr_isHermitian ((mem_span_iff _).mp x.2) ((mem_span_iff _).mp y.2))⟩)
    (fun x x' y => Subtype.ext (by simp [kr, add_kronecker, submatrix_add]))
    (fun t x y => Subtype.ext (by simp [kr, smul_kronecker, submatrix_smul]))
    (fun x y y' => Subtype.ext (by simp [kr, kronecker_add, submatrix_add]))
    (fun t x y => Subtype.ext (by simp [kr, kronecker_smul, submatrix_smul]))

/-- The Kronecker product on the real tensor product of the two spans. -/
def kronT (a b : ℕ) :
    (quantumSystem a).Space ⊗[ℝ] (quantumSystem b).Space →ₗ[ℝ] (quantumSystem (a * b)).Space :=
  TensorProduct.lift (kronBil a b)

theorem kronT_tmul {a b : ℕ} (x : (quantumSystem a).Space) (y : (quantumSystem b).Space) :
    (kronT a b (x ⊗ₜ y)).1 = kr x.1 y.1 := rfl

/-- The real part of a Kronecker product of complex matrices, split into Hermitian parts:
with `X = X₁ + i X₂` and `Y = Y₁ + i Y₂`, it is `X₁ ⊗ Y₁ - X₂ ⊗ Y₂`. -/
theorem kr_realPart {a b : ℕ} (X₁ X₂ : Matrix (Fin a) (Fin a) ℂ) (Y₁ Y₂ : Matrix (Fin b) (Fin b) ℂ)
    (h₁ : X₁.IsHermitian) (h₂ : X₂.IsHermitian) (h₃ : Y₁.IsHermitian) (h₄ : Y₂.IsHermitian) :
    (1 / 2 : ℝ) • (kr (X₁ + Complex.I • X₂) (Y₁ + Complex.I • Y₂) +
      (kr (X₁ + Complex.I • X₂) (Y₁ + Complex.I • Y₂))ᴴ) = kr X₁ Y₁ - kr X₂ Y₂ := by
  ext p q
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  simp only [kr, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, conjTranspose_apply,
    submatrix_apply, kroneckerMap_apply, smul_eq_mul, star_mul', star_add, h₁.apply, h₂.apply,
    h₃.apply, h₄.apply, hI, Complex.real_smul]
  push_cast
  linear_combination (X₂ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
    Y₂ (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2) * Complex.I_sq

/-- A matrix unit of the pair is a Kronecker product of matrix units of the parts. -/
theorem single_eq_kr {a b : ℕ} (p q : Fin (a * b)) (c : ℂ) :
    single p q c = kr (single (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 c)
      (single (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 1) := by
  rw [kr, single_kronecker_single, mul_one]
  ext r s
  simp only [submatrix_apply, single_apply, Prod.mk.eta, EmbeddingLike.apply_eq_iff_eq]

/-- **Products of local Hermitian matrices span the Hermitian matrices of the pair.** This is
the step where complex numbers are needed. Write any matrix of the pair as a sum of matrix
units, each a Kronecker product; split each factor into Hermitian parts
(`Composite.hermitian_decomposition`); the real part of the sum is then a real combination of
products of Hermitian matrices. A Hermitian matrix is its own real part. -/
theorem kron_onto (a b : ℕ) : Function.Surjective (kronT a b) := by
  let W : Submodule ℝ (Matrix (Fin (a * b)) (Fin (a * b)) ℂ) :=
    LinearMap.range ((span ℝ (quantumSystem (a * b)).states).subtype ∘ₗ kronT a b)
  have hprod (X Y) (hX : IsHermitian X) (hY : IsHermitian Y) : kr X Y ∈ W :=
    ⟨⟨X, (mem_span_iff X).mpr hX⟩ ⊗ₜ ⟨Y, (mem_span_iff Y).mpr hY⟩, rfl⟩
  let re : Matrix (Fin (a * b)) (Fin (a * b)) ℂ →ₗ[ℝ] Matrix (Fin (a * b)) (Fin (a * b)) ℂ :=
    { toFun := fun Z => (1 / 2 : ℝ) • (Z + Zᴴ)
      map_add' := fun Z Z' => by rw [conjTranspose_add, ← smul_add]; abel_nf
      map_smul' := fun t Z => by
        simp only [conjTranspose_smul, RingHom.id_apply, smul_add, smul_comm t (1 / 2 : ℝ)]
        rw [show star t = t from rfl] }
  have hkr (X : Matrix (Fin a) (Fin a) ℂ) (Y : Matrix (Fin b) (Fin b) ℂ) :
      kr X Y ∈ W.comap re := by
    obtain ⟨X₁, X₂, h₁, h₂, rfl⟩ := Composite.hermitian_decomposition X
    obtain ⟨Y₁, Y₂, h₃, h₄, rfl⟩ := Composite.hermitian_decomposition Y
    change (1 / 2 : ℝ) • (_ + _) ∈ W
    rw [kr_realPart X₁ X₂ Y₁ Y₂ h₁ h₂ h₃ h₄]
    exact W.sub_mem (hprod _ _ h₁ h₃) (hprod _ _ h₂ h₄)
  intro z
  have hz : (z.1 : Matrix (Fin (a * b)) (Fin (a * b)) ℂ).IsHermitian := (mem_span_iff _).mp z.2
  have hre : re z.1 = z.1 := by
    change (1 / 2 : ℝ) • (z.1 + z.1ᴴ) = z.1
    rw [hz.eq, ← two_smul ℝ z.1, smul_smul]
    norm_num
  have hmem : z.1 ∈ W.comap re := by
    rw [matrix_eq_sum_single z.1]
    refine sum_mem fun p _ => sum_mem fun q _ => ?_
    rw [single_eq_kr]
    exact hkr _ _
  obtain ⟨w, hw⟩ : z.1 ∈ W := by
    rw [← hre]
    exact hmem
  exact ⟨w, Subtype.ext hw⟩

/-- The Kronecker map is one to one, since both sides have dimension `a ^ 2 b ^ 2`. -/
theorem kron_injective (a b : ℕ) : Function.Injective (kronT a b) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr (kron_onto a b)
  rw [Module.finrank_tensorProduct]
  change (quantumSystem a).count * (quantumSystem b).count = (quantumSystem (a * b)).count
  rw [count_eq, count_eq, count_eq, mul_pow]

/-- The Kronecker product as a linear equivalence of real spaces. -/
def kronEquiv (a b : ℕ) :
    (quantumSystem a).Space ⊗[ℝ] (quantumSystem b).Space ≃ₗ[ℝ] (quantumSystem (a * b)).Space :=
  LinearEquiv.ofBijective (kronT a b) ⟨kron_injective a b, kron_onto a b⟩

/-- **Quantum theory meets local tomography and product preparations, in cone form.** The table of a
weighted state of `a b` levels is its expansion as a real combination of products of
Hermitian matrices of `a` and of `b` levels; the expansion exists and is unique by
`kron_onto` and `kron_injective`. The
Kronecker product of two states is a state of the pair, and its table is the product.
This file does not prove that the table equals the list of local averages
`trace (ρ (E ⊗ F))`; that those averages fix the state is `Composite.local_tomography_complex`.
-/
def quantumTables (a b : ℕ) :
    LocalTables (quantumSystem a) (quantumSystem b) (quantumSystem (a * b)) where
  table := (kronEquiv a b).symm.toLinearMap
  separates _ _ _ _ h := (kronEquiv a b).symm.injective h
  prepare x hx y hy :=
    ⟨kronT a b (x ⊗ₜ y), kr_posSemidef hx hy, (kronEquiv a b).symm_apply_apply _⟩

/-! ## the subspace conditions: one more level -/

/-- Padding with a zero row and column, as a real linear map. -/
def padL (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ where
  toFun := Universal.padLast
  map_add' X Y := by
    ext i j
    rcases h : Universal.levelEquiv n i with i' | u <;>
      rcases h' : Universal.levelEquiv n j with j' | u' <;>
      simp [Universal.padLast, Universal.pad, h, h']
  map_smul' t X := by
    ext i j
    rcases h : Universal.levelEquiv n i with i' | u <;>
      rcases h' : Universal.levelEquiv n j with j' | u' <;>
      simp [Universal.padLast, Universal.pad, h, h']

theorem padLast_posSemidef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef) :
    (Universal.padLast X).PosSemidef :=
  (Universal.pad_posSemidef X hX).submatrix _

theorem padLast_isHermitian {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) :
    (Universal.padLast X).IsHermitian :=
  (IsHermitian.fromBlocks hX (by simp) isHermitian_zero).submatrix _

/-- A weighted state of `n + 1` levels with no weight on the last level is a padded weighted
state of `n` levels. -/
theorem exists_padLast {n : ℕ} {σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hσ : σ.PosSemidef)
    (h0 : σ (Fin.last n) (Fin.last n) = 0) :
    ∃ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef ∧ σ = Universal.padLast ρ := by
  set e := Universal.levelEquiv n
  have hlast : e.symm (Sum.inr ()) = Fin.last n := by
    rw [Equiv.symm_apply_eq]
    exact (Universal.levelEquiv_last n).symm
  have hσ' : (σ.submatrix e.symm e.symm).PosSemidef := hσ.submatrix _
  have h0' : (σ.submatrix e.symm e.symm *
      (Universal.lastLevel : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ)).trace = 0 := by
    rw [Universal.trace_mul_lastLevel, submatrix_apply, hlast, h0]
  have key := Universal.eq_pad_of_never_last _ hσ' h0'
  refine ⟨(σ.submatrix e.symm e.symm).toBlocks₁₁, hσ'.submatrix Sum.inl, ?_⟩
  rw [Universal.padLast, ← key]
  ext i j
  simp [e]

/-- **Quantum theory meets the subspace conditions, in cone form.** The weighted states of `n` levels sit inside
those of `n + 1` levels as the padded matrices. They are the zero face of the effect that
reads the weight of the last level, and that effect is positive on the state that occupies
the last level. -/
def quantumFace (n : ℕ) : ProperFace (quantumSystem n) (quantumSystem (n + 1)) where
  embed := (padL n).restrict (p := span ℝ (quantumSystem n).states)
    (q := span ℝ (quantumSystem (n + 1)).states)
    fun X hX => (mem_span_iff _).mpr (padLast_isHermitian ((mem_span_iff X).mp hX))
  faithful x _ y _ h := by
    apply Subtype.ext
    ext i j
    have h' := congrArg (fun z : (quantumSystem (n + 1)).Space =>
      z.1 (Fin.castSucc i) (Fin.castSucc j)) h
    simpa [padL, Universal.padLast_castSucc] using h'
  effect :=
    { toFun := fun x => (x.1 (Fin.last n) (Fin.last n)).re
      map_add' := fun x y => by simp
      map_smul' := fun t x => by simp }
  nonneg b hb := by
    have h : (0 : ℂ) ≤ b.1 (Fin.last n) (Fin.last n) := PosSemidef.diag_nonneg hb
    exact (Complex.le_def.mp h).1
  face := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨padLast_posSemidef hx, ?_⟩
      change (Universal.padLast x.1 (Fin.last n) (Fin.last n)).re = 0
      simp [Universal.padLast_last_row]
    · rintro ⟨hz, hz0⟩
      have hz0' : (z.1 (Fin.last n) (Fin.last n)).re = 0 := hz0
      have h : (0 : ℂ) ≤ z.1 (Fin.last n) (Fin.last n) := PosSemidef.diag_nonneg hz
      have hl : z.1 (Fin.last n) (Fin.last n) = 0 :=
        Complex.ext hz0' (by simpa using ((Complex.le_def.mp h).2).symm)
      obtain ⟨ρ, hρ, hρz⟩ := exists_padLast hz hl
      exact ⟨⟨ρ, subset_span hρ⟩, hρ, Subtype.ext hρz.symm⟩
  possible := by
    let v : Fin (n + 1) → ℂ := Pi.single (Fin.last n) 1
    refine ⟨⟨vecMulVec v (star v), subset_span (posSemidef_vecMulVec_self_star v)⟩,
      posSemidef_vecMulVec_self_star v, ?_⟩
    change 0 < (vecMulVec v (star v) (Fin.last n) (Fin.last n)).re
    simp [v, vecMulVec_apply]

/-! ## The weight chart of the qubit -/

/-- The solid unit ball, the normalized states of the qubit in the coordinates `(x, y, z)`. -/
def blochBall : Set (ℝ × ℝ × ℝ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 ≤ 1}

/-- The total weight and the three ball coordinates of a `2 × 2` matrix. For a Hermitian
matrix of trace one these are `1` and the point `(x, y, z)` of `Qubit.ρ`. -/
def qubitCoords : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ × ℝ × ℝ × ℝ where
  toFun X := ((X 0 0 + X 1 1).re, 2 * (X 1 0).re, 2 * (X 1 0).im, (X 0 0 - X 1 1).re)
  map_add' X Y := by
    simp only [Matrix.add_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Prod.mk_add_mk]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  map_smul' t X := by
    simp only [Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.sub_re, RingHom.id_apply,
      Prod.smul_mk, smul_eq_mul, zero_mul, sub_zero, add_zero]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

/-- The coordinates of the state `Qubit.ρ x y z` are weight `1` and the point `(x, y, z)`. -/
theorem qubitCoords_ρ (x y z : ℝ) : qubitCoords (Qubit.ρ x y z) = (1, x, y, z) := by
  change ((Qubit.ρ x y z 0 0 + Qubit.ρ x y z 1 1).re, 2 * (Qubit.ρ x y z 1 0).re,
    2 * (Qubit.ρ x y z 1 0).im, (Qubit.ρ x y z 0 0 - Qubit.ρ x y z 1 1).re) = _
  simp only [Qubit.ρ_eq, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> ring

/-- A Hermitian `2 × 2` matrix with all four coordinates zero is zero. -/
theorem eq_zero_of_qubitCoords {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian)
    (h : qubitCoords X = 0) : X = 0 := by
  have h00 : star (X 0 0) = X 0 0 := by simpa using congrFun (congrFun hX 0) 0
  have h11 : star (X 1 1) = X 1 1 := by simpa using congrFun (congrFun hX 1) 1
  have h01 : star (X 1 0) = X 0 1 := by simpa using congrFun (congrFun hX 0) 1
  have hc : ((X 0 0 + X 1 1).re, 2 * (X 1 0).re, 2 * (X 1 0).im, (X 0 0 - X 1 1).re) =
      ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) := h
  simp only [Prod.mk.injEq, Complex.add_re, Complex.sub_re] at hc
  simp only [Complex.ext_iff, Complex.star_def, Complex.conj_re, Complex.conj_im] at h00 h11 h01
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> constructor <;> linarith

/-- **The weight chart of the qubit.** The chart records the total weight and the three ball
coordinates. A weighted state of weight `t > 0` is `t` times `Qubit.ρ x y z` for a point of
the ball (`Qubit.hermitian_trace_one`, `Qubit.ρ_posSemidef_iff`); weight `0` leaves only the
zero matrix. -/
def qubitChart : WeightedChart (quantumSystem 2) blochBall where
  coords := qubitCoords ∘ₗ (span ℝ (quantumSystem 2).states).subtype
  faithful := by
    intro x hx y hy h
    have hxh : (x.1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := (show x.1.PosSemidef from hx).1
    have hyh : (y.1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := (show y.1.PosSemidef from hy).1
    have hd : qubitCoords (x.1 - y.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact h
    exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_qubitCoords (hxh.sub hyh) hd))
  image := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hX : (x.1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := hx
      have d0 := (Complex.le_def.mp (hX.diag_nonneg (i := 0)))
      have d1 := (Complex.le_def.mp (hX.diag_nonneg (i := 1)))
      simp only [Complex.zero_re, Complex.zero_im] at d0 d1
      set t := (x.1 0 0 + x.1 1 1).re with ht
      have htr : x.1.trace = (t : ℂ) := by
        rw [trace_fin_two, Complex.ext_iff]
        simp [ht, ← d0.2, ← d1.2]
      rcases eq_or_lt_of_le (show 0 ≤ t by simp [ht]; linarith [d0.1, d1.1]) with h0 | hpos
      · have hz : x.1 = 0 := hX.trace_eq_zero_iff.mp (by rw [htr, ← h0]; simp)
        refine ⟨0, le_rfl, 0, by simp [blochBall], ?_⟩
        simp [hz]
      · set M := t⁻¹ • x.1 with hM
        have hMp : M.PosSemidef := (quantumSystem 2).scale hX t⁻¹ (inv_nonneg.mpr hpos.le)
        have hMt : M.trace = 1 := by
          rw [hM, trace_smul, htr, Complex.real_smul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
        obtain ⟨⟨a, b, c⟩, hr, -⟩ := Qubit.hermitian_trace_one M hMp.1 hMt
        have hx' : x.1 = t • M := by rw [hM, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        refine ⟨t, hpos.le, (a, b, c), ?_, ?_⟩
        · have := (Qubit.ρ_posSemidef_iff a b c).mp (hr ▸ hMp)
          exact this
        · change qubitCoords x.1 = _
          rw [hx', map_smul, hr, qubitCoords_ρ]
    · rintro ⟨t, ht, ⟨a, b, c⟩, hr, rfl⟩
      have hp : (Qubit.ρ a b c).PosSemidef := (Qubit.ρ_posSemidef_iff a b c).mpr hr
      have hs : (t • Qubit.ρ a b c).PosSemidef := (quantumSystem 2).scale hp t ht
      refine ⟨⟨t • Qubit.ρ a b c, subset_span hs⟩, hs, ?_⟩
      change qubitCoords (t • Qubit.ρ a b c) = _
      rw [map_smul, qubitCoords_ρ]

/-- The ball has interior points: the origin, for one. -/
theorem blochBall_interior : (interior blochBall).Nonempty := by
  refine ⟨0, interior_mono (s := {v : ℝ × ℝ × ℝ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 < 1}) ?_ ?_⟩
  · intro v hv
    exact le_of_lt (show v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 < 1 from hv)
  · rw [(isOpen_lt (by fun_prop) continuous_const).interior_eq]
    simp

/-- The ball coordinates form a space of dimension 3. -/
theorem finrank_three : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
  simp [Module.finrank_prod]

/-! ## The count applied to quantum theory -/

/-- **Quantum theory meets the hypotheses of the count.** For all numbers of levels, the
Kronecker product gives `LocalTables` and padding gives `ProperFace`. -/
theorem quantum_meets_count_hypotheses :
    (∀ a b, Nonempty (LocalTables (quantumSystem a) (quantumSystem b)
      (quantumSystem (a * b)))) ∧
    (∀ n, Nonempty (ProperFace (quantumSystem n) (quantumSystem (n + 1)))) :=
  ⟨fun a b => ⟨quantumTables a b⟩, fun n => ⟨quantumFace n⟩⟩

/-- **local tomography and product preparations, named apart.** For each pair of quantum systems the table
of `quantumTables` is local tomography (`StateCount.LocalTomography`), and product
preparations (`StateCount.ProductPreparations`) hold for it. This is the quantum
counterpart of `StateCount.classical_meets_parts`. -/
theorem quantum_meets_parts (a b : ℕ) :
    ∃ T : LocalTomography (quantumSystem a) (quantumSystem b) (quantumSystem (a * b)),
      ProductPreparations T :=
  ⟨⟨(quantumTables a b).table, (quantumTables a b).separates⟩, (quantumTables a b).prepare⟩

/-- The count of quantum theory multiplies, derived from `quantumTables`. -/
theorem quantum_count_multiplies : Counting.CountMultiplies (K quantumSystem) :=
  count_multiplies quantumSystem fun a b _ _ => quantumTables a b

/-- The count of quantum theory grows, derived from `quantumFace`. -/
theorem quantum_count_increases : Counting.CountIncreases (K quantumSystem) :=
  count_increases quantumSystem fun n _ => quantumFace n

/-- **The power law holds for quantum theory, with exponent 2.** The count theorem, fed the
cone-form hypotheses that quantum theory meets, gives `K N = N ^ r` for one whole number
`r ≥ 1`; and `K N = N ^ 2` says that `r = 2`. -/
theorem quantum_power_law :
    ∃ r : ℕ, 1 ≤ r ∧ (∀ n, 1 ≤ n → K quantumSystem n = n ^ r) ∧ r = 2 := by
  obtain ⟨r, hr, h⟩ :=
    Counting.counting_power_law _ quantum_count_multiplies quantum_count_increases
  refine ⟨r, hr, h, ?_⟩
  have h2 := h 2 (by norm_num)
  rw [K_eq] at h2
  exact (Nat.pow_right_injective le_rfl h2).symm

/-- **The count of Step 3, applied to quantum theory with all its inputs.** `dimension_choices`
takes local tables, the zero faces and the weight chart of the bit. Quantum theory supplies
all three (`quantumTables`, `quantumFace`, `qubitChart`). The ball of the qubit has dimension
`3`, so `3 + 1 = 2 ^ r`, and `r = 2`. -/
theorem quantum_dimension_choices :
    ∃ r : ℕ, 1 ≤ r ∧ Module.finrank ℝ (ℝ × ℝ × ℝ) + 1 = 2 ^ r ∧
      Module.finrank ℝ (ℝ × ℝ × ℝ) = 2 ^ r - 1 ∧ r = 2 := by
  obtain ⟨r, hr, h1, h2⟩ := dimension_choices quantumSystem (fun a b _ _ => quantumTables a b)
    (fun n _ => quantumFace n) qubitChart blochBall_interior
  refine ⟨r, hr, h1, h2, ?_⟩
  rw [finrank_three] at h1
  exact Nat.pow_right_injective le_rfl (h1.symm.trans (by norm_num) : 2 ^ r = 2 ^ 2)


end

end FromAxioms.QuantumCone
