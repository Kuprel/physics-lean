import math.TwoBits

/-!
# Turns about the pole from pure-state reachability: the bit that is half of a pair

`ThreeDimensions.interacting_bits_force_three_dimensions` proves that a bit which can share a
bit with a partner lives in a ball of at most three dimensions. One of its assumptions, `hL`,
says that each ball of the pair can be turned about its pole by every rotation. This file
uses pure-state reachability, locality and the theorem `SphereRecovery.turns_from_transitivity` instead.

## The setting

As in `ThreeDimensions`, a bit is a ball of dimension `d = n + 1`. Its coordinates are
`Coord n`: the first runs along the pole and the other `n` run across it. So `d` is odd
exactly when `n` is even, and the counting of Step 3 (`d = 2 ^ r - 1`) makes `d` odd.

* **pure-state reachability for one bit** (`BitGroup`). The reversible changes of the bit form a closed group `𝒢` of
  orthogonal matrices. Any pure state, a unit vector, can be carried to any other by a change
  in `𝒢` that is joined to doing nothing by a continuous path inside `𝒢`.
* **Locality.** A reversible change of one bit is still allowed when the bit is half of a
  pair. The main theorems use this only for changes that keep the pole (`hloc`);
  `link_needs_three_of_local` states it one bit at a time, as the axiom reads.

Locality is stated for the group `𝒢` and not for every symmetry of the ball. Every orthogonal
map is a symmetry of the ball, mirrors included, and a mirror of one bit of a pair is not a
physical change. For two qubits it carries the tables `[[a, b], [b, -a]]` of the shared bit
to `[[a, b], [-b, a]]`, outside their span.

## What transitivity gives

`SphereRecovery.turns_from_transitivity` proves `TurnsFromTransitivity`,
the conclusion of Masanes and Müller (2011), Section IV E. This file
takes the result as `hTT` so the dimension argument can be used independently.
A closed connected transitive rotation group in odd ambient dimension
contains all pole rotations or acts in dimension seven with a copy of
SU(3) fixing the pole. The exceptional group G₂ realizes the second case.

## The proof

* With every turn about the pole the old theorem applies.
* For `G₂` the turns about the pole include `1 ⊗ U` on `ℝ² ⊗ ℝ³`, for every rotation `U` of
  `ℝ³`, in a suitable frame. `block_heart` shows that a nonzero linear space of tables closed under these
  turns from both sides has at least `3 * 3 = 9` dimensions. the subspace conditions for the pair allows at most
  `n + 1 = 7`. So `G₂` is excluded.

## Main results

* `block_heart`, `blocks_bound`: the algebra for block turns.
* `TransitiveRotations`, `TurnsFromTransitivity`, `BitGroup`, `BitGroup.core`.
* `link_needs_three_of_transitive`, `link_needs_three_of_local`: `n + 1 ≤ 3` for odd `d`.
* `two_le_of_bitGroup`: pure-state reachability alone gives `d ≥ 2`.
* `bit_has_three_dimensions_of_transitive`: with the counting of Step 3, `n + 1 = 3`.
* `rotations_bitGroup`, `qubit_meets_transitive_hypotheses`: the hypotheses can all hold, with
  the qubit and the group of all rotations of a ball of three dimensions.
* `rotations_transitiveRotations`, `rotations_first_case`: for that group the pole theorem
  holds, in its first case, by a direct proof.
-/

namespace Theory.Turns

open Matrix Theory.ThreeDimensions
open scoped Kronecker

variable {n : ℕ}

/-! ## Changing each bit of a pair -/

/-- Change the first bit by `A` and the second bit by `B`, in ball coordinates. The states of
the two bits move by `A` and `B`, and the table of correlations `T` becomes `A T Bᵀ`. -/
def localPair (A B : Matrix (Coord n) (Coord n) ℝ) : Pair n →ₗ[ℝ] Pair n where
  toFun ω := (A *ᵥ ω.1, B *ᵥ ω.2.1, A * ω.2.2 * Bᵀ)
  map_add' ω ω' := by simp [Matrix.mulVec_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c ω := by simp [Matrix.mulVec_smul]

/-- A turn of each ball about its pole is the change `localPair` of the two turns. -/
theorem turn_eq_localPair (R S : Matrix (Fin n) (Fin n) ℝ) :
    turn R S = localPair (aboutPole R) (aboutPole S) := rfl

/-- Changing both bits at once is changing the second and then the first. -/
theorem localPair_eq_comp (A B : Matrix (Coord n) (Coord n) ℝ) (ω : Pair n) :
    localPair A B ω = localPair A 1 (localPair 1 B ω) := by
  simp [localPair, Matrix.mul_assoc]

/-! ## The count with any set of turns about the pole -/

/-- Nonnegative joint weights, the first assumption of
`ThreeDimensions.interacting_bits_force_three_dimensions`: for every state and every pair of
measurements, one on each bit, the probability of two yes answers is not negative. -/
def Nonneg (𝒮 : Set (Pair n)) : Prop :=
  ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b

section Core

variable {𝒮 : Set (Pair n)} {𝒦 : Set (Matrix (Fin n) (Fin n) ℝ)}

/-- Turns about the poles from a set `𝒦` of allowed turns carry the shared bit into itself. -/
theorem turn_mem_sharedBit_of (hP : Nonneg 𝒮)
    (hL : ∀ R ∈ 𝒦, ∀ S ∈ 𝒦, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮)
    {R S : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ 𝒦) (hS : S ∈ 𝒦) {ω : Pair n}
    (hω : ω ∈ sharedBit 𝒮) : turn R S ω ∈ sharedBit 𝒮 := by
  obtain ⟨s, M, rfl⟩ := sharedBit_shape hP hω
  refine ⟨hL R hR S hS _ hω.1, ?_⟩
  rw [turn_shape]
  exact weight_shape s _

/-- The same turns carry the differences of states of the shared bit into themselves. -/
theorem turn_mem_vectorSpan_of (hP : Nonneg 𝒮)
    (hL : ∀ R ∈ 𝒦, ∀ S ∈ 𝒦, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮)
    {R S : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ 𝒦) (hS : S ∈ 𝒦) {v : Pair n}
    (hv : v ∈ vectorSpan ℝ (sharedBit 𝒮)) : turn R S v ∈ vectorSpan ℝ (sharedBit 𝒮) := by
  have hle : (vectorSpan ℝ (sharedBit 𝒮)).map (turn R S) ≤ vectorSpan ℝ (sharedBit 𝒮) := by
    rw [vectorSpan_def, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨v, ⟨ω₁, h₁, ω₂, h₂, rfl⟩, rfl⟩
    show turn R S (ω₁ - ω₂) ∈ _
    rw [map_sub]
    exact Set.vsub_mem_vsub (turn_mem_sharedBit_of hP hL hR hS h₁)
      (turn_mem_sharedBit_of hP hL hR hS h₂)
  exact hle (Submodule.mem_map_of_mem hv)

/-- The tables are carried into themselves by `M ↦ R M Sᵀ` for allowed turns `R`, `S`. -/
theorem tables_mul_mem (hP : Nonneg 𝒮) (hL : ∀ R ∈ 𝒦, ∀ S ∈ 𝒦, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮)
    {R S : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ 𝒦) (hS : S ∈ 𝒦)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ tables 𝒮) : R * M * Sᵀ ∈ tables 𝒮 := by
  have h := turn_mem_vectorSpan_of hP hL hR hS (Submodule.mem_comap.mp hM)
  rw [turn_across] at h
  exact Submodule.mem_comap.mpr h

/-- From the subspace conditions for the pair: the tables have at least `n` and at most `n + 1` dimensions. -/
theorem tables_bounds (hP : Nonneg 𝒮)
    (hSubspace : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1) :
    n ≤ Module.finrank ℝ (tables 𝒮) ∧ Module.finrank ℝ (tables 𝒮) ≤ n + 1 := by
  have hlow := finrank_vectorSpan_le hP
  have hup := finrank_tables_le 𝒮
  omega

end Core

/-! ## The block heart

Turning every block of a table by the same rotation `U`. With three coordinates or more
inside a block, a nonzero linear space of tables closed under these turns, from both sides, holds a
whole copy `C ⊗ M_m(ℝ)`, so it has at least `m * m` dimensions. -/

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- `Y ↦ C ⊗ Y`, as a linear map. -/
def kronLeft (C : Matrix ι ι ℝ) :
    Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (ι × Fin m) (ι × Fin m) ℝ :=
  Matrix.kroneckerBilinear (R := ℝ) C

omit [Fintype ι] [DecidableEq ι] in
theorem kronLeft_apply (C : Matrix ι ι ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) :
    kronLeft C Y = C ⊗ₖ Y := rfl

/-- The same turn `U` in every block: the matrix `1 ⊗ U`. -/
def blockTurn (ι : Type*) [DecidableEq ι] (U : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (ι × Fin m) (ι × Fin m) ℝ :=
  (1 : Matrix ι ι ℝ) ⊗ₖ U

omit [Fintype ι] in
theorem blockTurn_eq (U : Matrix (Fin m) (Fin m) ℝ) :
    blockTurn ι U = kronLeft (1 : Matrix ι ι ℝ) U := rfl

omit [Fintype ι] in
/-- Half turns in every block add up to the matrix that keeps coordinate `i` of every block. -/
theorem blockTurn_keep {i p q : Fin m} (hp : p ≠ i) (hq : q ≠ i) (hpq : p ≠ q) :
    blockTurn ι (Matrix.diagonal (Pi.single i (1 : ℝ))) =
      (1 / 4 : ℝ) • (1 - blockTurn ι (halfTurn i p) - blockTurn ι (halfTurn i q) +
        blockTurn ι (halfTurn p q)) := by
  simp only [blockTurn_eq]
  rw [keep_eq_halfTurns hp hq hpq, map_smul, map_add, map_sub, map_sub, kronLeft_apply 1 1,
    one_kronecker_one]

theorem block_keep_row_mem (hm : 3 ≤ m) {𝒯 : Submodule ℝ (Matrix (ι × Fin m) (ι × Fin m) ℝ)}
    (hL : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, ∀ T ∈ 𝒯, blockTurn ι U * T ∈ 𝒯)
    {T : Matrix (ι × Fin m) (ι × Fin m) ℝ} (hT : T ∈ 𝒯) (i : Fin m) :
    blockTurn ι (Matrix.diagonal (Pi.single i (1 : ℝ))) * T ∈ 𝒯 := by
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_two_others hm i
  rw [blockTurn_keep hp hq hpq, Matrix.smul_mul, add_mul, sub_mul, sub_mul, one_mul]
  exact 𝒯.smul_mem _ (𝒯.add_mem (𝒯.sub_mem (𝒯.sub_mem hT (hL _ (halfTurn_mem i p) T hT))
    (hL _ (halfTurn_mem i q) T hT)) (hL _ (halfTurn_mem p q) T hT))

theorem block_keep_col_mem (hm : 3 ≤ m) {𝒯 : Submodule ℝ (Matrix (ι × Fin m) (ι × Fin m) ℝ)}
    (hR : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, ∀ T ∈ 𝒯, T * blockTurn ι U ∈ 𝒯)
    {T : Matrix (ι × Fin m) (ι × Fin m) ℝ} (hT : T ∈ 𝒯) (j : Fin m) :
    T * blockTurn ι (Matrix.diagonal (Pi.single j (1 : ℝ))) ∈ 𝒯 := by
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_two_others hm j
  rw [blockTurn_keep hp hq hpq, Matrix.mul_smul, mul_add, mul_sub, mul_sub, mul_one]
  exact 𝒯.smul_mem _ (𝒯.add_mem (𝒯.sub_mem (𝒯.sub_mem hT (hR _ (halfTurn_mem j p) T hT))
    (hR _ (halfTurn_mem j q) T hT)) (hR _ (halfTurn_mem p q) T hT))

/-- Keeping block row `i` and block column `j` leaves `C ⊗ E_ij`, with `C` the `(i, j)`
entries of all blocks. -/
theorem block_keep_row_col (T : Matrix (ι × Fin m) (ι × Fin m) ℝ) (i j : Fin m) :
    blockTurn ι (Matrix.diagonal (Pi.single i (1 : ℝ))) * T *
        blockTurn ι (Matrix.diagonal (Pi.single j (1 : ℝ))) =
      (Matrix.of fun a b => T (a, i) (b, j)) ⊗ₖ Matrix.single i j (1 : ℝ) := by
  ext ⟨a, k⟩ ⟨b, l⟩
  rw [blockTurn, blockTurn, ← Matrix.diagonal_one, diagonal_kronecker_diagonal,
    diagonal_kronecker_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, kronecker_apply]
  by_cases hk : k = i
  · subst hk
    by_cases hl : l = j
    · subst hl
      simp
    · simp [hl, Ne.symm hl]
  · simp [hk, Pi.single_apply, Ne.symm hk]

omit [Fintype ι] [DecidableEq ι] in
theorem kronLeft_injective {C : Matrix ι ι ℝ} (hC : C ≠ 0) :
    Function.Injective (kronLeft (m := m) C) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Y hY
  obtain ⟨a, b, hab⟩ : ∃ a b, C a b ≠ 0 := by
    by_contra h
    exact hC (by ext a b; by_contra hab; exact h ⟨a, b, hab⟩)
  ext k l
  have h := congrFun (congrFun hY (a, k)) (b, l)
  rw [kronLeft_apply, kronecker_apply] at h
  simpa [hab] using h

/-- **The block heart.** Let `m ≥ 3`, and let `𝒯` be a set of tables on `ι × Fin m` that is
closed under adding and scaling. If `𝒯` is closed under `T ↦ (1 ⊗ U) T` and `T ↦ T (1 ⊗ U)`
for every rotation `U` of `ℝ^m`, and `𝒯` holds a table that is not zero, then `𝒯` has at
least `m * m` dimensions. -/
theorem block_heart (hm : 3 ≤ m) (𝒯 : Submodule ℝ (Matrix (ι × Fin m) (ι × Fin m) ℝ))
    (hL : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, ∀ T ∈ 𝒯, blockTurn ι U * T ∈ 𝒯)
    (hR : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, ∀ T ∈ 𝒯, T * blockTurn ι U ∈ 𝒯)
    (hne : 𝒯 ≠ ⊥) : m * m ≤ Module.finrank ℝ 𝒯 := by
  obtain ⟨T, hT, hT0⟩ := (Submodule.ne_bot_iff 𝒯).mp hne
  obtain ⟨⟨a, i⟩, ⟨b, j⟩, hij⟩ : ∃ p q, T p q ≠ 0 := by
    by_contra h
    exact hT0 (by ext p q; by_contra hpq; exact h ⟨p, q, hpq⟩)
  set C : Matrix ι ι ℝ := Matrix.of fun a b => T (a, i) (b, j) with hCdef
  have hC : C ≠ 0 := by
    intro h
    exact hij (by simpa [hCdef] using congrFun (congrFun h a) b)
  -- the tables `Y` with `C ⊗ Y` in `𝒯`
  let 𝒯' : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ) := 𝒯.comap (kronLeft C)
  have hE : Matrix.single i j (1 : ℝ) ∈ 𝒯' := by
    show kronLeft C _ ∈ 𝒯
    rw [kronLeft_apply, ← block_keep_row_col]
    exact block_keep_col_mem hm hR (block_keep_row_mem hm hL hT i) j
  have hL' : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, ∀ Y ∈ 𝒯', U * Y ∈ 𝒯' := by
    intro U hU Y hY
    have h := hL U hU _ hY
    show kronLeft C _ ∈ 𝒯
    rw [kronLeft_apply] at h ⊢
    rwa [blockTurn, ← mul_kronecker_mul, Matrix.one_mul] at h
  have hR' : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, ∀ Y ∈ 𝒯', Y * U ∈ 𝒯' := by
    intro U hU Y hY
    have h := hR U hU _ hY
    show kronLeft C _ ∈ 𝒯
    rw [kronLeft_apply] at h ⊢
    rwa [blockTurn, ← mul_kronecker_mul, Matrix.mul_one] at h
  have hne' : 𝒯' ≠ ⊥ := by
    intro h
    have h0 : Matrix.single i j (1 : ℝ) = 0 := by
      have := hE
      rw [h] at this
      exact (Submodule.mem_bot ℝ).mp this
    have := congrFun (congrFun h0 i) j
    simp at this
  have htop : 𝒯' = ⊤ := invariant_subspace_is_everything hm 𝒯' hL' hR' hne'
  have hmap : 𝒯'.map (kronLeft C) ≤ 𝒯 := Submodule.map_comap_le _ _
  calc m * m = Module.finrank ℝ 𝒯' := by
        rw [htop, finrank_top, Module.finrank_matrix]; simp
    _ = Module.finrank ℝ (𝒯'.map (kronLeft C)) :=
        (Submodule.equivMapOfInjective _ (kronLeft_injective hC) 𝒯').finrank_eq
    _ ≤ Module.finrank ℝ 𝒯 := Submodule.finrank_mono hmap

end Blocks

/-! ## Turns in a moved frame -/

section Frame

variable {𝒮 : Set (Pair n)} {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- Read a table in the frame `P`, with the coordinates renamed by `e`. -/
def inFrame (e : Fin n ≃ ι × Fin m) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (ι × Fin m) (ι × Fin m) ℝ where
  toFun M := (Pᵀ * M * P).submatrix e.symm e.symm
  map_add' M N := by
    ext a b
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by
    ext a b
    simp

omit [Fintype ι] [DecidableEq ι] in
theorem inFrame_apply (e : Fin n ≃ ι × Fin m) (P M : Matrix (Fin n) (Fin n) ℝ) :
    inFrame e P M = (Pᵀ * M * P).submatrix e.symm e.symm := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem inFrame_injective (e : Fin n ≃ ι × Fin m) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : Pᵀ * P = 1) : Function.Injective (inFrame e P) := by
  have hP' : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
  intro M N h
  have h1 : Pᵀ * M * P = Pᵀ * N * P := by
    have := congrArg (fun X => X.submatrix e e) h
    simpa [inFrame_apply, Matrix.submatrix_submatrix] using this
  calc M = P * (Pᵀ * M * P) * Pᵀ := by
        simp only [← Matrix.mul_assoc, hP', Matrix.one_mul]
        rw [Matrix.mul_assoc, hP', Matrix.mul_one]
    _ = P * (Pᵀ * N * P) * Pᵀ := by rw [h1]
    _ = N := by
        simp only [← Matrix.mul_assoc, hP', Matrix.one_mul]
        rw [Matrix.mul_assoc, hP', Matrix.mul_one]

/-- The turn `U` in every block, written in the frame `P`. -/
def framedTurn (e : Fin n ≃ ι × Fin m) (P : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P * (blockTurn ι U).submatrix e e * Pᵀ

theorem inFrame_framedTurn_mul (e : Fin n ≃ ι × Fin m) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : Pᵀ * P = 1) (U V : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    inFrame e P (framedTurn e P U * M * (framedTurn e P V)ᵀ) =
      blockTurn ι U * inFrame e P M * (blockTurn ι V)ᵀ := by
  have hmid : Pᵀ * (framedTurn e P U * M * (framedTurn e P V)ᵀ) * P =
      (blockTurn ι U).submatrix e e * (Pᵀ * M * P) * ((blockTurn ι V).submatrix e e)ᵀ := by
    simp only [framedTurn, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc Pᵀ P, hP, Matrix.one_mul, Matrix.mul_one]
  rw [inFrame_apply, hmid, inFrame_apply, Matrix.transpose_submatrix,
    ← Matrix.submatrix_mul_equiv _ _ _ e.symm _, ← Matrix.submatrix_mul_equiv _ _ _ e.symm _]
  simp [Matrix.submatrix_submatrix]

omit [Fintype ι] in
theorem blockTurn_one : blockTurn ι (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  rw [blockTurn, one_kronecker_one]

omit [Fintype ι] in
theorem blockTurn_transpose (U : Matrix (Fin m) (Fin m) ℝ) :
    (blockTurn ι U)ᵀ = blockTurn ι Uᵀ := by
  rw [blockTurn, blockTurn, ← kroneckerMap_transpose, Matrix.transpose_one]

/-- **Block turns in a frame bound the dimension.** Let `m ≥ 3`, split the `n` directions
across the pole into blocks of size `m` (the renaming `e`) inside an orthonormal frame `P`,
and suppose that turning both balls about their poles by the same rotation `U` of `ℝ^m` in
every block, any `U` on the first ball and any `V` on the second, carries states to states.
With `n ≥ 1`, nonnegative weights and the subspace conditions for the pair, `m * m ≤ n + 1`. -/
theorem blocks_bound (hn : 1 ≤ n) (hP : Nonneg 𝒮)
    (hSubspace : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1) (hm : 3 ≤ m)
    (e : Fin n ≃ ι × Fin m) {P : Matrix (Fin n) (Fin n) ℝ} (hPP : Pᵀ * P = 1)
    (hL : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ,
      ∀ V ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, ∀ ω ∈ 𝒮,
        turn (framedTurn e P U) (framedTurn e P V) ω ∈ 𝒮) :
    m * m ≤ n + 1 := by
  set 𝒦 : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {R | ∃ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, R = framedTurn e P U} with h𝒦
  have hL𝒦 : ∀ R ∈ 𝒦, ∀ S ∈ 𝒦, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮 := by
    rintro R ⟨U, hU, rfl⟩ S ⟨V, hV, rfl⟩ ω hω
    exact hL U hU V hV ω hω
  have hone : (1 : Matrix (Fin m) (Fin m) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ :=
    one_mem_rotations
  let 𝒯 := (tables 𝒮).map (inFrame e P)
  have hleft : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, ∀ T ∈ 𝒯,
      blockTurn ι U * T ∈ 𝒯 := by
    rintro U hU _ ⟨M, hM, rfl⟩
    refine ⟨_, tables_mul_mem hP hL𝒦 ⟨U, hU, rfl⟩ ⟨1, hone, rfl⟩ hM, ?_⟩
    simp only [inFrame_framedTurn_mul e hPP, Matrix.transpose_one, blockTurn_one,
      Matrix.mul_one]
  have hright : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, ∀ T ∈ 𝒯,
      T * blockTurn ι U ∈ 𝒯 := by
    rintro U hU _ ⟨M, hM, rfl⟩
    refine ⟨_, tables_mul_mem hP hL𝒦 ⟨1, hone, rfl⟩ ⟨Uᵀ, transpose_mem_rotations hU, rfl⟩ hM,
      ?_⟩
    simp only [inFrame_framedTurn_mul e hPP, blockTurn_transpose, Matrix.transpose_transpose,
      blockTurn_one, Matrix.one_mul]
  have hfin : Module.finrank ℝ 𝒯 = Module.finrank ℝ (tables 𝒮) :=
    (Submodule.equivMapOfInjective _ (inFrame_injective e hPP) _).finrank_eq.symm
  have hne : 𝒯 ≠ ⊥ := by
    intro h
    have h0 : Module.finrank ℝ 𝒯 = 0 := by rw [h, finrank_bot]
    have := (tables_bounds hP hSubspace).1
    omega
  have := block_heart hm 𝒯 hleft hright hne
  have := (tables_bounds hP hSubspace).2
  omega

end Frame

/-! ## The turns about a pole obtained from transitivity -/

/-- A matrix is a rotation exactly when it keeps lengths and has determinant one. This is
`ThreeDimensions.mem_rotations_iff` for any finite set of coordinates. -/
theorem mem_rotations_iff' {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ} :
    Q ∈ Matrix.specialOrthogonalGroup ι ℝ ↔ Q * Qᵀ = 1 ∧ Q.det = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]

/-- **A closed connected group of rotations that moves every pure state to every other.**
The set `𝒢` holds the identity, is closed under products and transposes (so it is a group),
consists of rotations of the ball, is a closed and connected set of matrices, and carries every
unit vector to every other. Being closed and made of rotations, it is compact. These are the
hypotheses of the classification of groups that act transitively on a sphere. -/
structure TransitiveRotations (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) : Prop where
  one_mem : (1 : Matrix (Coord n) (Coord n) ℝ) ∈ 𝒢
  mul_mem : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A * B ∈ 𝒢
  transpose_mem : ∀ A ∈ 𝒢, Aᵀ ∈ 𝒢
  rotations : 𝒢 ⊆ Matrix.specialOrthogonalGroup (Coord n) ℝ
  closed : IsClosed 𝒢
  connected : IsConnected 𝒢
  transitive : ∀ u v : Coord n → ℝ, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → ∃ A ∈ 𝒢, A *ᵥ u = v

/-- The real `6 × 6` form of a complex `3 × 3` matrix, `[[Re U, Im U], [-Im U, Re U]]`
(Masanes and Müller 2011, eq. (23)), indexed by `Fin 2 × Fin 3`. It is the matrix of `U`
acting on `ℂ³ = ℝ³ ⊕ ℝ³` for the complex structure opposite to the usual one, so the matrices
`realify U` for `U` in `SU(3)` form the usual real copy of `SU(3)` inside `SO(6)`. -/
noncomputable def realify (U : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ U.map Complex.re +
    !![(0 : ℝ), 1; -1, 0] ⊗ₖ U.map Complex.im

/-- **The turns about a pole that transitivity gives.** Let the ball have
odd dimension `d = n + 1` (so `n` is even), and let `𝒢` be a closed connected group of
rotations of it that carries every unit vector to every other (`TransitiveRotations`). Then
one of two things holds.

* `𝒢` holds every rotation about the pole, `aboutPole R` for every `R` in `SO(n)`.
* `n = 6`, and in some orthonormal frame `P` across the pole, with the six directions named
  `Fin 2 × Fin 3`, `𝒢` holds the turn about the pole by `realify U` for every `U` in `SU(3)`.

This is the conclusion of Masanes and Müller, "A derivation of quantum theory from physical
requirements", New J. Phys. 13, 063001 (2011), Section IV E, written in the coordinates
`Coord n` of this project. `SphereRecovery.turns_from_transitivity` proves the result
in Lean. The published argument uses two theorems.

1. The classification of compact connected Lie groups that act transitively and effectively
   on a sphere: Montgomery and Samelson, "Transformation groups of spheres", Ann. of Math. 44
   (1943); Borel, "Some remarks about Lie groups transitive on spheres and tori", Bull. Amer.
   Math. Soc. 55 (1949); Onishchik (1963). On a sphere of even dimension `d - 1` the only such
   groups are `SO(d)` and, for `d = 7`, the exceptional group `G₂`. Here `𝒢` is a Lie group
   (a closed group of matrices), it acts faithfully, and by transitivity it has no invariant
   subspace. So `𝒢` is `SO(d)`, which gives the first case, or `d = 7` and `𝒢` is `G₂` in its
   seven-dimensional representation, moved by an orthogonal change of frame.
2. The rotations in `G₂` that keep a unit vector form `SU(3)`, acting on the six directions
   across that vector as on `ℂ³` (Fulton and Harris, Representation Theory, Exercise 22.27;
   Masanes and Müller, eq. (23)). This gives the second case.

The statement covers every odd `d`. The first case is automatic at `d = 1` and is
proved directly at `d = 3` in `SphereThree`. For odd `d ≥ 5`, the classification of
the entire group is `SphereRecovery.higher_sphere_classification`. -/
def TurnsFromTransitivity : Prop :=
  ∀ (n : ℕ) (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)), Even n → TransitiveRotations 𝒢 →
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, aboutPole R ∈ 𝒢) ∨
    ∃ (e : Fin n ≃ Fin 2 × Fin 3) (P : Matrix (Fin n) (Fin n) ℝ), Pᵀ * P = 1 ∧
      ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ,
        aboutPole (P * (realify U).submatrix e e * Pᵀ) ∈ 𝒢

/-! ## pure-state reachability for one bit, and the closed connected group it contains -/

/-- **pure-state reachability for one bit, in ball coordinates.** The reversible changes of the bit form a set `𝒢`
of orthogonal matrices that holds the identity, is closed under products and transposes, and
is a closed set. Any pure state reaches any other by a change in `𝒢` that is joined to the
identity by a continuous path inside `𝒢`. -/
structure BitGroup (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) : Prop where
  one_mem : (1 : Matrix (Coord n) (Coord n) ℝ) ∈ 𝒢
  mul_mem : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A * B ∈ 𝒢
  transpose_mem : ∀ A ∈ 𝒢, Aᵀ ∈ 𝒢
  orthogonal : ∀ A ∈ 𝒢, Aᵀ * A = 1
  closed : IsClosed 𝒢
  transitive : ∀ u v : Coord n → ℝ, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 →
    ∃ A ∈ 𝒢, JoinedIn 𝒢 1 A ∧ A *ᵥ u = v

/-- **pure-state reachability gives a closed connected transitive group of rotations.** The closure of the part of
`𝒢` that is joined to the identity by a path in `𝒢` meets `TransitiveRotations`, and it lies
inside `𝒢`. Its matrices have determinant one because the determinant is `1` or `-1` on `𝒢`
and cannot jump on a connected set. -/
theorem BitGroup.core {𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)} (h : BitGroup 𝒢) :
    TransitiveRotations (closure (pathComponentIn 𝒢 1)) ∧
      closure (pathComponentIn 𝒢 1) ⊆ 𝒢 := by
  set C := pathComponentIn 𝒢 (1 : Matrix (Coord n) (Coord n) ℝ) with hC
  have hC𝒢 : C ⊆ 𝒢 := pathComponentIn_subset
  have one_mem : (1 : Matrix (Coord n) (Coord n) ℝ) ∈ C := mem_pathComponentIn_self h.one_mem
  have mul_mem : ∀ A ∈ C, ∀ B ∈ C, A * B ∈ C := by
    intro A hA B hB
    have h1 : JoinedIn 𝒢 B (A * B) := by
      have := hA.map (f := fun X => X * B) (continuous_id.matrix_mul continuous_const).continuousOn
      simp only [Matrix.one_mul] at this
      exact this.mono (by rintro _ ⟨X, hX, rfl⟩; exact h.mul_mem X hX B (hC𝒢 hB))
    exact JoinedIn.trans hB h1
  have tr_mem : ∀ A ∈ C, Aᵀ ∈ C := by
    intro A hA
    have := hA.map (f := Matrix.transpose) continuous_id.matrix_transpose.continuousOn
    rw [Matrix.transpose_one] at this
    exact this.mono (by rintro _ ⟨X, hX, rfl⟩; exact h.transpose_mem X hX)
  let S₀ : Submonoid (Matrix (Coord n) (Coord n) ℝ) :=
    { carrier := C, mul_mem' := fun {A B} hA hB => mul_mem A hA B hB, one_mem' := one_mem }
  have hsub : closure C ⊆ 𝒢 := closure_minimal hC𝒢 h.closed
  have hconn : IsConnected (closure C) :=
    (isPathConnected_pathComponentIn h.one_mem).isConnected.closure
  refine ⟨⟨subset_closure one_mem, fun A hA B hB => ?_, fun A hA => ?_, fun A hA => ?_,
    isClosed_closure, hconn, fun u v hu hv => ?_⟩, hsub⟩
  · exact S₀.topologicalClosure.mul_mem hA hB
  · have himg := image_closure_subset_closure_image (f := Matrix.transpose) (s := C)
      continuous_id.matrix_transpose ⟨A, hA, rfl⟩
    exact closure_mono (by rintro _ ⟨X, hX, rfl⟩; exact tr_mem X hX) himg
  · have horth : Aᵀ * A = 1 := h.orthogonal A (hsub hA)
    have hsq : ∀ B ∈ closure C, B.det * B.det = 1 := by
      intro B hB
      have e := congrArg Matrix.det (h.orthogonal B (hsub hB))
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at e
    have hdet : A.det = 1 := by
      rcases mul_self_eq_one_iff.mp (hsq A hA) with h1 | h1
      · exact h1
      · exfalso
        have hivt := hconn.isPreconnected.intermediate_value hA (subset_closure one_mem)
          (f := Matrix.det) (continuous_id.matrix_det).continuousOn
        rw [h1, Matrix.det_one] at hivt
        obtain ⟨B, hB, hB0⟩ :=
          hivt (show (0 : ℝ) ∈ Set.Icc (-1) 1 from ⟨by norm_num, by norm_num⟩)
        have := hsq B hB
        rw [hB0] at this
        norm_num at this
    exact mem_rotations_iff'.mpr ⟨mul_eq_one_comm.mp horth, hdet⟩
  · obtain ⟨A, -, hA, hAuv⟩ := h.transitive u v hu hv
    exact ⟨A, subset_closure hA, hAuv⟩

/-- A rotation across the pole gives a rotation of the whole ball. -/
theorem aboutPole_mem_rotations {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    aboutPole R ∈ Matrix.specialOrthogonalGroup (Coord n) ℝ := by
  rw [mem_rotations_iff'] at hR ⊢
  constructor
  · rw [aboutPole_transpose, aboutPole, aboutPole, Matrix.fromBlocks_multiply]
    simp [hR.1, Matrix.fromBlocks_one]
  · rw [aboutPole, Matrix.det_fromBlocks_zero₂₁, hR.2]
    simp

/-! ## The dimension bound for a bit that is half of a pair -/

/-- **Two bits that share a bit live in at most three dimensions, from pure-state reachability.** Let the ball have
odd dimension `d = n + 1`. Use `TurnsFromTransitivity` (`hTT`); pure-state reachability for one bit,
with reversible changes `𝒢` (`hG`); that changes in `𝒢` that keep the pole, made on either
bit or both, carry states of the pair to states (`hloc`); nonnegative weights (`hP`); and the subspace conditions
for the pair (`hSubspace`). Then `n + 1 ≤ 3`. The turns about the poles are no longer assumed. -/
theorem link_needs_three_of_transitive (hTT : TurnsFromTransitivity) (𝒮 : Set (Pair n))
    (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) (hG : BitGroup 𝒢)
    (hloc : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A *ᵥ pole n = pole n → B *ᵥ pole n = pole n →
      ∀ ω ∈ 𝒮, localPair A B ω ∈ 𝒮)
    (hP : Nonneg 𝒮) (hSubspace : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1)
    (hn : Even n) : n + 1 ≤ 3 := by
  obtain ⟨hcore, hsub⟩ := hG.core
  rcases hTT n _ hn hcore with hSO | ⟨e, P, hPP, hU⟩
  · refine interacting_bits_force_three_dimensions 𝒮 hP ?_ hSubspace
    intro R hR S hS ω hω
    rw [turn_eq_localPair]
    exact hloc _ (hsub (hSO R hR)) _ (hsub (hSO S hS)) (aboutPole_mulVec_pole R)
      (aboutPole_mulVec_pole S) ω hω
  · have hn6 : n = 6 := by simpa using Fintype.card_congr e
    subst hn6
    have hreal : ∀ V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        V.map (algebraMap ℝ ℂ) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
          realify (V.map (algebraMap ℝ ℂ)) = blockTurn (Fin 2) V := by
      intro V hV
      rw [mem_rotations_iff'] at hV
      refine ⟨Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
        have hc : (V.map (algebraMap ℝ ℂ))ᴴ = Vᵀ.map (algebraMap ℝ ℂ) := by
          ext i j
          simp [Matrix.conjTranspose_apply]
        rw [hc, ← (algebraMap ℝ ℂ).mapMatrix_apply, ← (algebraMap ℝ ℂ).mapMatrix_apply,
          ← map_mul, hV.1, map_one]
      · rw [← (algebraMap ℝ ℂ).mapMatrix_apply, ← RingHom.map_det, hV.2, map_one]
      · ext ⟨a, i⟩ ⟨b, j⟩
        simp [realify, blockTurn]
    have hturn : ∀ V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        aboutPole (framedTurn e P V) ∈ 𝒢 := by
      intro V hV
      have h := hsub (hU _ (hreal V hV).1)
      rwa [(hreal V hV).2] at h
    have := blocks_bound (by norm_num) hP hSubspace (by norm_num) e hPP fun U hU V hV ω hω => by
      rw [turn_eq_localPair]
      exact hloc _ (hturn U hU) _ (hturn V hV) (aboutPole_mulVec_pole _)
        (aboutPole_mulVec_pole _) ω hω
    omega

/-- **The same bound with locality one bit at a time.** Here locality reads as the axiom does:
every reversible change in `𝒢` of the first bit alone (`hleft`), or of the second bit alone
(`hright`), carries states of the pair to states. The other assumptions are those of
`link_needs_three_of_transitive`, and again `n + 1 ≤ 3`. -/
theorem link_needs_three_of_local (hTT : TurnsFromTransitivity) (𝒮 : Set (Pair n))
    (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) (hG : BitGroup 𝒢)
    (hleft : ∀ A ∈ 𝒢, ∀ ω ∈ 𝒮, localPair A 1 ω ∈ 𝒮)
    (hright : ∀ B ∈ 𝒢, ∀ ω ∈ 𝒮, localPair 1 B ω ∈ 𝒮)
    (hP : Nonneg 𝒮) (hSubspace : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1)
    (hn : Even n) : n + 1 ≤ 3 :=
  link_needs_three_of_transitive hTT 𝒮 𝒢 hG
    (fun A hA B hB _ _ ω hω => by
      rw [localPair_eq_comp]
      exact hleft A hA _ (hright B hB ω hω))
    hP hSubspace hn

/-- A rotation of a ball of one dimension cannot carry the pole to its opposite. So pure-state reachability forces
at least two dimensions. -/
theorem two_le_of_bitGroup {𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)} (hG : BitGroup 𝒢) :
    2 ≤ n + 1 := by
  by_contra hlt
  have hn0 : n = 0 := by omega
  subst hn0
  obtain ⟨hcore, -⟩ := hG.core
  have hu : pole 0 ⬝ᵥ pole 0 = 1 := pole_dotProduct_pole
  have hv : (-pole 0) ⬝ᵥ (-pole 0) = 1 := by rw [neg_dotProduct_neg, hu]
  obtain ⟨A, hA, hAv⟩ := hcore.transitive _ _ hu hv
  have hrot := mem_rotations_iff'.mp (hcore.rotations hA)
  let _ : Unique (Coord 0) :=
    ⟨⟨Sum.inl ()⟩, fun x => by rcases x with ⟨⟩ | i; rfl; exact i.elim0⟩
  have hentry : A (Sum.inl ()) (Sum.inl ()) = -1 := by
    have := congrFun hAv (Sum.inl ())
    rw [mulVec_pole] at this
    simpa [pole] using this
  have hdet := hrot.2
  rw [Matrix.det_unique] at hdet
  have hd : (default : Coord 0) = Sum.inl () := Subsingleton.elim _ _
  rw [hd, hentry] at hdet
  norm_num at hdet

/-- **The bit has three dimensions, from pure-state reachability, locality and the pole theorem.** Take the
assumptions of `link_needs_three_of_transitive` without the parity of `n`, and add the
counting of Step 3 as in `ThreeDimensions.bit_has_three_dimensions_of_count`: `K N` numbers fix
a state of `N` levels, `K` multiplies when systems are joined (`hmul`), grows with `N`
(`hmono`), and a bit needs `n + 2` numbers (`hK`). Then the ball has three dimensions. The
counting makes `d = n + 1` odd, and pure-state reachability makes `d ≥ 2`, so no separate flip of the pole is
needed. -/
theorem bit_has_three_dimensions_of_transitive (hTT : TurnsFromTransitivity)
    (𝒮 : Set (Pair n)) (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) (hG : BitGroup 𝒢)
    (hloc : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A *ᵥ pole n = pole n → B *ᵥ pole n = pole n →
      ∀ ω ∈ 𝒮, localPair A B ω ∈ 𝒮)
    (hP : Nonneg 𝒮) (hSubspace : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1)
    (K : ℕ → ℕ) (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b) (hK : K 2 = n + 1 + 1) : n + 1 = 3 := by
  obtain ⟨r, hr1, hr, -⟩ := Theory.Counting.bit_dimension K hmul hmono (n + 1) hK
  have heven : Even n := by
    have h2r : Even (2 ^ r) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    rw [← hr] at h2r
    have : Even (n + 2) := by simpa [add_assoc] using h2r
    exact (Nat.even_add.mp this).mpr even_two
  have h3 := link_needs_three_of_transitive hTT 𝒮 𝒢 hG hloc hP hSubspace heven
  exact (three_of_counting h3 (two_le_of_bitGroup hG) hr).1

/-! ## The qubit meets every hypothesis

Take `n = 2`, a ball of three dimensions, and let `𝒢` be the group of all its rotations. This
section checks that `𝒢` meets pure-state reachability (`rotations_bitGroup`), that it meets the hypotheses of the
pole theorem and its first case (`rotations_transitiveRotations`, `rotations_first_case`),
and that with `qubitShared` and the complex count every hypothesis of
`bit_has_three_dimensions_of_transitive` other than `hTT` holds. -/

section Qubit

/-- The rotations of a ball of three dimensions, as a set of matrices. -/
abbrev rotationsThree : Set (Matrix (Coord 2) (Coord 2) ℝ) :=
  Matrix.specialOrthogonalGroup (Coord 2) ℝ

/-- The transpose of a rotation is a rotation, for any finite set of coordinates. -/
theorem transpose_mem_rotations' {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup ι ℝ) :
    Qᵀ ∈ Matrix.specialOrthogonalGroup ι ℝ := by
  rw [mem_rotations_iff'] at hQ ⊢
  refine ⟨?_, by rw [Matrix.det_transpose]; exact hQ.2⟩
  rw [Matrix.transpose_transpose]
  exact mul_eq_one_comm.mp hQ.1

/-- A rotation `Q` keeps lengths: `Qᵀ Q = 1`. -/
theorem rotation_transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup ι ℝ) : Qᵀ * Q = 1 :=
  mul_eq_one_comm.mp (mem_rotations_iff'.mp hQ).1

/-- The rotations form a closed set of matrices. -/
theorem isClosed_rotations {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsClosed (Matrix.specialOrthogonalGroup ι ℝ : Set (Matrix ι ι ℝ)) := by
  have h : (Matrix.specialOrthogonalGroup ι ℝ : Set (Matrix ι ι ℝ)) =
      {Q | Q * Qᵀ = 1} ∩ {Q | Q.det = 1} :=
    Set.ext fun Q => mem_rotations_iff'
  rw [h]
  exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose)
    continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)

/-- Renaming the coordinates of a rotation gives a rotation. -/
theorem submatrix_mem_rotations {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : κ ≃ ι) {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup ι ℝ) :
    Q.submatrix e e ∈ Matrix.specialOrthogonalGroup κ ℝ := by
  rw [mem_rotations_iff'] at hQ ⊢
  refine ⟨?_, by rw [Matrix.det_submatrix_equiv_self, hQ.2]⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hQ.1, Matrix.submatrix_one_equiv]

/-- An orthogonal matrix keeps dot products. -/
theorem orthogonal_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : Aᵀ * A = 1) (x y : ι → ℝ) : (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA,
    Matrix.one_mulVec]

/-- A continuous family of matrices in `F` that starts at the identity joins the identity to
its value at time one, inside `F`. -/
theorem joinedIn_of_line {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Set (Matrix ι ι ℝ)}
    {f : ℝ → Matrix ι ι ℝ} (hf : Continuous f) (h0 : f 0 = 1) (hF : ∀ t, f t ∈ F) :
    JoinedIn F 1 (f 1) :=
  JoinedIn.ofLine hf.continuousOn h0 rfl (by rintro _ ⟨t, -, rfl⟩; exact hF t)

/-- In a set closed under products, being joined to the identity is kept by products. -/
theorem joinedIn_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Set (Matrix ι ι ℝ)}
    (hmul : ∀ A ∈ F, ∀ B ∈ F, A * B ∈ F) {A B : Matrix ι ι ℝ}
    (hA : JoinedIn F 1 A) (hB : JoinedIn F 1 B) : JoinedIn F 1 (A * B) := by
  have h1 : JoinedIn F A (A * B) := by
    have := hB.map (f := fun X => A * X) (continuous_const.matrix_mul continuous_id).continuousOn
    simp only [Matrix.mul_one] at this
    exact this.mono (by rintro _ ⟨X, hX, rfl⟩; exact hmul A hA.target_mem X hX)
  exact hA.trans h1

/-- In a set closed under transposes, being joined to the identity is kept by transposes. -/
theorem joinedIn_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Set (Matrix ι ι ℝ)}
    (htr : ∀ A ∈ F, Aᵀ ∈ F) {A : Matrix ι ι ℝ} (hA : JoinedIn F 1 A) : JoinedIn F 1 Aᵀ := by
  have := hA.map (f := Matrix.transpose) continuous_id.matrix_transpose.continuousOn
  rw [Matrix.transpose_one] at this
  exact this.mono (by rintro _ ⟨X, hX, rfl⟩; exact htr X hX)

/-- Every point of the plane is `r (cos φ, sin φ)` with `r ≥ 0` and `r² = x² + y²`. -/
theorem exists_polar (x y : ℝ) : ∃ r φ : ℝ, 0 ≤ r ∧ r ^ 2 = x ^ 2 + y ^ 2 ∧
    r * Real.cos φ = x ∧ r * Real.sin φ = y := by
  refine ⟨‖(⟨x, y⟩ : ℂ)‖, Complex.arg ⟨x, y⟩, norm_nonneg _, ?_, Complex.norm_mul_cos_arg _,
    Complex.norm_mul_sin_arg _⟩
  rw [Complex.sq_norm, Complex.normSq_mk]
  ring

/-- The turn of the plane by the angle `φ`. -/
noncomputable def planeTurn (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]

theorem planeTurn_mem (φ : ℝ) : planeTurn φ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  have h := Real.sin_sq_add_cos_sq φ
  rw [mem_rotations_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [planeTurn, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination h
  · rw [Matrix.det_fin_two]
    simp [planeTurn]
    linear_combination h

theorem planeTurn_zero : planeTurn 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeTurn]

theorem continuous_planeTurn (φ : ℝ) : Continuous fun t => planeTurn (t * φ) :=
  continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [planeTurn] <;> fun_prop

/-- Every rotation of the plane is a turn by some angle. -/
theorem eq_planeTurn {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : ∃ φ, R = planeTurn φ := by
  obtain ⟨r1, r2, r3⟩ := rotation_two hR
  obtain ⟨ρ, φ, hρ0, hρ2, hc, hs⟩ := exists_polar (R 0 0) (R 1 0)
  have hρ : ρ = 1 := by
    refine (pow_eq_one_iff_of_nonneg hρ0 two_ne_zero).mp ?_
    rw [hρ2, r2, neg_sq]
    linarith
  subst hρ
  refine ⟨φ, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeTurn] <;> linarith

/-- The coordinates of a ball of three dimensions, numbered `0, 1, 2` with the pole first. -/
def coordThree : Coord 2 ≃ Fin 3 where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := ![Sum.inl (), Sum.inr 0, Sum.inr 1]
  left_inv := by
    intro a
    rcases a with ⟨⟩ | i
    · rfl
    · fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

/-- The tilt of the pole toward the first direction across it, by the angle `θ`, with the
coordinates numbered `0, 1, 2`. -/
noncomputable def tiltThree (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- The same tilt in the coordinates `Coord 2`. -/
noncomputable def tilt (θ : ℝ) : Matrix (Coord 2) (Coord 2) ℝ :=
  (tiltThree θ).submatrix coordThree coordThree

theorem tilt_mem (θ : ℝ) : tilt θ ∈ rotationsThree := by
  refine submatrix_mem_rotations coordThree ?_
  have h := Real.sin_sq_add_cos_sq θ
  rw [mem_rotations_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [tiltThree, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination h
  · rw [Matrix.det_fin_three]
    simp [tiltThree]
    linear_combination h

theorem tilt_zero : tilt 0 = 1 := by
  have h : tiltThree 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tiltThree]
  rw [tilt, h, Matrix.submatrix_one_equiv]

theorem continuous_tilt (θ : ℝ) : Continuous fun t => tilt (t * θ) := by
  have h : Continuous fun t => tiltThree (t * θ) :=
    continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp [tiltThree] <;> fun_prop
  exact h.matrix_submatrix _ _

theorem rotationsThree_mul : ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree, A * B ∈ rotationsThree :=
  fun _ hA _ hB => Submonoid.mul_mem _ hA hB

/-- A turn about the pole is joined to the identity among the rotations. -/
theorem joinedIn_aboutPole_planeTurn (φ : ℝ) :
    JoinedIn rotationsThree 1 (aboutPole (planeTurn φ)) := by
  have h := joinedIn_of_line (F := rotationsThree) (f := fun t => aboutPole (planeTurn (t * φ)))
    (continuous_const.matrix_fromBlocks continuous_const continuous_const
      (continuous_planeTurn φ))
    (by simp [planeTurn_zero, aboutPole, Matrix.fromBlocks_one])
    (fun t => aboutPole_mem_rotations (planeTurn_mem _))
  simpa using h

/-- A tilt of the pole is joined to the identity among the rotations. -/
theorem joinedIn_tilt (θ : ℝ) : JoinedIn rotationsThree 1 (tilt θ) := by
  have h := joinedIn_of_line (F := rotationsThree) (f := fun t => tilt (t * θ))
    (continuous_tilt θ) (by simp [tilt_zero]) (fun t => tilt_mem _)
  simpa using h

/-- **Every pure state is reached from the pole along a path of rotations.** For a unit vector
`u` of a ball of three dimensions there is a rotation `A`, joined to the identity among the
rotations, that carries the pole to `u`: a tilt by the polar angle, then a turn about the pole
by the azimuth. -/
theorem exists_reach (u : Coord 2 → ℝ) (hu : u ⬝ᵥ u = 1) :
    ∃ A ∈ rotationsThree, JoinedIn rotationsThree 1 A ∧ A *ᵥ pole 2 = u := by
  rw [dotProduct_self_two] at hu
  obtain ⟨r, φ, hr0, hr2, hx, hy⟩ := exists_polar (u (Sum.inr 0)) (u (Sum.inr 1))
  obtain ⟨ρ, θ, hρ0, hρ2, hc, hs⟩ := exists_polar (u (Sum.inl ())) r
  have hρ : ρ = 1 := (pow_eq_one_iff_of_nonneg hρ0 two_ne_zero).mp (by linarith)
  subst hρ
  refine ⟨aboutPole (planeTurn φ) * tilt θ,
    rotationsThree_mul _ (aboutPole_mem_rotations (planeTurn_mem φ)) _ (tilt_mem θ),
    joinedIn_mul rotationsThree_mul (joinedIn_aboutPole_planeTurn φ) (joinedIn_tilt θ), ?_⟩
  funext a
  rcases a with ⟨⟩ | i
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply, aboutPole, tilt,
      coordThree, tiltThree, planeTurn, pole]
    linarith
  · fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.mul_apply, aboutPole, tilt, coordThree, tiltThree, planeTurn, pole]
      linear_combination Real.cos φ * hs + hx
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.mul_apply, aboutPole, tilt, coordThree, tiltThree, planeTurn, pole]
      linear_combination Real.sin φ * hs + hy

/-- **The rotations of a ball of three dimensions meet pure-state reachability.** -/
theorem rotations_bitGroup : BitGroup rotationsThree where
  one_mem := Submonoid.one_mem _
  mul_mem := rotationsThree_mul
  transpose_mem := fun _ hA => transpose_mem_rotations' hA
  orthogonal := fun _ hA => rotation_transpose_mul hA
  closed := isClosed_rotations
  transitive u v hu hv := by
    obtain ⟨A, hA, hjA, hAu⟩ := exists_reach u hu
    obtain ⟨B, hB, hjB, hBv⟩ := exists_reach v hv
    refine ⟨B * Aᵀ, rotationsThree_mul _ hB _ (transpose_mem_rotations' hA),
      joinedIn_mul rotationsThree_mul hjB
        (joinedIn_transpose (fun _ h => transpose_mem_rotations' h) hjA), ?_⟩
    rw [← hAu, Matrix.mulVec_mulVec, Matrix.mul_assoc, rotation_transpose_mul hA,
      Matrix.mul_one, hBv]

/-- A rotation of the ball that keeps the pole is a turn about the pole by a rotation of the
`n` directions across it. -/
theorem eq_aboutPole_of_mulVec_pole {A : Matrix (Coord n) (Coord n) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Coord n) ℝ) (hp : A *ᵥ pole n = pole n) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, A = aboutPole R := by
  have horth := rotation_transpose_mul hA
  have hcol : ∀ a, A a (Sum.inl ()) = pole n a := fun a => by rw [← mulVec_pole A a, hp]
  have hrow : ∀ a, A (Sum.inl ()) a = pole n a := by
    have h : Aᵀ *ᵥ pole n = pole n := by
      conv_lhs => rw [← hp]
      rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]
    intro a
    have := congrFun h a
    rwa [mulVec_pole, Matrix.transpose_apply] at this
  have hA' : A = aboutPole A.toBlocks₂₂ := by
    ext a b
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · simpa [aboutPole, pole] using hcol (Sum.inl ())
    · simpa [aboutPole, pole] using hrow (Sum.inr j)
    · simpa [aboutPole, pole] using hcol (Sum.inr i)
    · simp [aboutPole, Matrix.toBlocks₂₂]
  refine ⟨A.toBlocks₂₂, ?_, hA'⟩
  rw [hA'] at hA
  obtain ⟨h1, h2⟩ := mem_rotations_iff'.mp hA
  rw [mem_rotations_iff]
  refine ⟨?_, ?_⟩
  · rw [aboutPole_transpose, aboutPole, aboutPole, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one] at h1
    simpa using (Matrix.fromBlocks_inj.mp h1).2.2.2
  · rwa [aboutPole, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at h2

/-- The rotations of a ball of three dimensions form a path-connected set. -/
theorem isPathConnected_rotationsThree : IsPathConnected rotationsThree := by
  refine ⟨1, Submonoid.one_mem _, fun {A} hA => ?_⟩
  have hu : (A *ᵥ pole 2) ⬝ᵥ (A *ᵥ pole 2) = 1 := by
    rw [orthogonal_dotProduct (rotation_transpose_mul hA), pole_dotProduct_pole]
  obtain ⟨B, hB, hjB, hBu⟩ := exists_reach _ hu
  have hC : Bᵀ * A ∈ rotationsThree := rotationsThree_mul _ (transpose_mem_rotations' hB) _ hA
  have hCp : (Bᵀ * A) *ᵥ pole 2 = pole 2 := by
    rw [← Matrix.mulVec_mulVec, ← hBu, Matrix.mulVec_mulVec, rotation_transpose_mul hB,
      Matrix.one_mulVec]
  obtain ⟨R, hR, hCR⟩ := eq_aboutPole_of_mulVec_pole hC hCp
  obtain ⟨φ, rfl⟩ := eq_planeTurn hR
  have hBB : B * Bᵀ = 1 := (mem_rotations_iff'.mp hB).1
  have hAeq : A = B * aboutPole (planeTurn φ) := by
    rw [← hCR, ← Matrix.mul_assoc, hBB, Matrix.one_mul]
  rw [hAeq]
  exact joinedIn_mul rotationsThree_mul hjB (joinedIn_aboutPole_planeTurn φ)

/-- **The rotations of a ball of three dimensions meet the hypotheses of the pole
theorem.** They form a closed connected group of rotations that carries every unit vector to
every other. -/
theorem rotations_transitiveRotations : TransitiveRotations rotationsThree where
  one_mem := Submonoid.one_mem _
  mul_mem := rotationsThree_mul
  transpose_mem := fun _ hA => transpose_mem_rotations' hA
  rotations := fun _ hA => hA
  closed := isClosed_rotations
  connected := isPathConnected_rotationsThree.isConnected
  transitive u v hu hv := by
    obtain ⟨A, hA, -, hAuv⟩ := rotations_bitGroup.transitive u v hu hv
    exact ⟨A, hA, hAuv⟩

/-- **The pole theorem holds for the rotations of a ball of three dimensions, in its first
case.** The group meets the hypotheses of `TurnsFromTransitivity` with `n = 2`, and it holds
every rotation about the pole. So, for this group, the conclusion of the pole theorem is
proved here directly. -/
theorem rotations_first_case : TransitiveRotations rotationsThree ∧
    ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, aboutPole R ∈ rotationsThree :=
  ⟨rotations_transitiveRotations, fun _ hR => aboutPole_mem_rotations hR⟩

/-- Rotations of each ball of two qubits that keep the poles carry the shared bit of two
qubits, `qubitShared`, into itself. -/
theorem qubitShared_local : ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree,
    A *ᵥ pole 2 = pole 2 → B *ᵥ pole 2 = pole 2 →
      ∀ ω ∈ qubitShared, localPair A B ω ∈ qubitShared := by
  intro A hA B hB hAp hBp ω hω
  obtain ⟨R, hR, rfl⟩ := eq_aboutPole_of_mulVec_pole hA hAp
  obtain ⟨S, hS, rfl⟩ := eq_aboutPole_of_mulVec_pole hB hBp
  rw [← turn_eq_localPair]
  exact qubitShared_turn R hR S hS ω hω

/-- **The hypotheses of `bit_has_three_dimensions_of_transitive` can hold together.** Take
`n = 2`, the rotations of a ball of three dimensions as the reversible changes, the shared bit
of two qubits `qubitShared` as the set of states, and the complex count `K N = N ^ 2`. Then pure-state reachability,
locality for changes that keep the pole, nonnegative weights, the subspace conditions for the pair and the three
counting laws all hold. -/
theorem qubit_meets_transitive_hypotheses :
    BitGroup rotationsThree ∧
    (∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree, A *ᵥ pole 2 = pole 2 →
      B *ᵥ pole 2 = pole 2 → ∀ ω ∈ qubitShared, localPair A B ω ∈ qubitShared) ∧
    Nonneg qubitShared ∧
    Module.finrank ℝ (vectorSpan ℝ (sharedBit qubitShared)) = 2 + 1 ∧
    Counting.CountMultiplies Counting.Kcomplex ∧ Counting.CountIncreases Counting.Kcomplex ∧
    Counting.Kcomplex 2 = 2 + 1 + 1 :=
  ⟨rotations_bitGroup, qubitShared_local, qubitShared_weight_nonneg, finrank_qubitShared,
    Counting.complex_multiplies, Counting.complex_increases, rfl⟩

/-- `bit_has_three_dimensions_of_transitive` applied to the hypotheses of
`qubit_meets_transitive_hypotheses`. It checks that those are exactly its hypotheses with
`n = 2`, given the pole theorem, where its conclusion `2 + 1 = 3` holds. -/
theorem qubit_bit_has_three_dimensions_of_transitive (hTT : TurnsFromTransitivity) :
    2 + 1 = 3 :=
  bit_has_three_dimensions_of_transitive hTT qubitShared rotationsThree rotations_bitGroup
    qubitShared_local qubitShared_weight_nonneg finrank_qubitShared Counting.Kcomplex
    Counting.complex_multiplies Counting.complex_increases rfl

end Qubit

/-! ## From product measurements to three dimensions

The two halves of the argument meet here. `TwoBits` reads the pair's states as tables of
odds and turns exact bit tests for product measurements into nonnegative weights, and the subspace conditions for the pair
into the dimension of the shared bit. This file turns pure-state reachability and locality, with the sphere
classification, into the turns about the pole that `ThreeDimensions` needs. -/

section Pairs

open TwoBits

/-- **The bit has three dimensions.** Take a bit whose states form a ball of dimension
`n + 1`, and a pair of such bits. The hypotheses are:
* `hTT` is the pole theorem proved by `SphereRecovery.turns_from_transitivity`.
* `hG`: pure-state reachability for the bit, a closed group of rotations that carries every pure state to every
  other along a path inside the group;
* `hloc`: a change of one bit that keeps its pole, made on each half of the pair, is an
  allowed change of the pair;
* `hprod`: exact bit tests for product measurements, so the odds of two yes answers are not negative;
* `hSubspace`: the subspace conditions for the pair, so the states the pair shares with one bit form a bit;
* `K`: the count of numbers that fix a state multiplies over pairs and grows, with `K 2`
  numbers for a bit.

Then the ball has three dimensions. -/
theorem bit_has_three_dimensions (hTT : TurnsFromTransitivity) (𝒮 : Set (Pair n))
    (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) (hG : BitGroup 𝒢)
    (hloc : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A *ᵥ pole n = pole n → B *ᵥ pole n = pole n →
      ∀ ω ∈ 𝒮, localPair A B ω ∈ 𝒮)
    (hprod : ∀ ω ∈ 𝒮, ∀ e f : Rule n, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f)
    (hSubspace : SharedIsBit 𝒮) (K : ℕ → ℕ) (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b) (hK : K 2 = n + 1 + 1) : n + 1 = 3 :=
  bit_has_three_dimensions_of_transitive hTT 𝒮 𝒢 hG hloc (weight_nonneg_of_products hprod)
    (sharedBit_dimension hSubspace) K hmul hmono hK

end Pairs

end Theory.Turns
