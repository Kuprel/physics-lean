import FromAxioms.Turns

/-!
# Pole turns spread tables

`Turns.TurnsFromTransitivity` names the turns about a pole. The uses in
`link_needs_three_of_transitive` need less: no nonzero space of tables closed
under those turns has dimension `n` or `n + 1`. `PoleTurnsSpreadAt` is that
statement. `Even n` is an argument, because the claim is false for odd `n`.

The algebra below does not use the classification. `TurnsFromTransitivity`
implies `PoleTurnsSpreadAt` for `4 ≤ n`. The qubit at `n = 2` needs neither.
-/

namespace FromAxioms.Spread

open Matrix
open FromAxioms.ThreeDimensions
open FromAxioms.Turns
open FromAxioms.TwoBits
open FromAxioms.Counting

variable {n : ℕ}

/-- Rotations of `ℝ^k`, as a set of matrices. -/
abbrev so (k : ℕ) : Set (Matrix (Fin k) (Fin k) ℝ) :=
  Matrix.specialOrthogonalGroup (Fin k) ℝ

/-- The turns about the pole that `𝒢` holds. -/
def poleTurns (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {R | aboutPole R ∈ 𝒢}

@[simp]
theorem mem_poleTurns {𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)}
    {R : Matrix (Fin n) (Fin n) ℝ} : R ∈ poleTurns 𝒢 ↔ aboutPole R ∈ 𝒢 :=
  Iff.rfl

/-- Tables closed under `M ↦ R * M * Sᵀ` for every turn `R`, `S` in `𝒦`. -/
def TwoSided (𝒦 : Set (Matrix (Fin n) (Fin n) ℝ))
    (𝒯 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∀ R ∈ 𝒦, ∀ S ∈ 𝒦, ∀ M ∈ 𝒯, R * M * Sᵀ ∈ 𝒯

/-- A weak sufficient form of the turns about the pole, implied by
`TurnsFromTransitivity` when `4 ≤ n`. `hn` is part of the statement: it is not
made for odd `n`. The uses need only that the dimension is not `n` or `n + 1`,
since `tables_bounds` already puts it in that range. -/
def PoleTurnsSpreadAt (n : ℕ) (_hn : Even n) : Prop :=
  ∀ 𝒢 : Set (Matrix (Coord n) (Coord n) ℝ), TransitiveRotations 𝒢 →
    ∀ 𝒯 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
      TwoSided (poleTurns 𝒢) 𝒯 → 𝒯 ≠ ⊥ →
        Module.finrank ℝ 𝒯 ≠ n ∧ Module.finrank ℝ 𝒯 ≠ n + 1

/-- Block turns in an orthonormal frame give at least `m * m` dimensions. -/
theorem framed_tables_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : 3 ≤ m) (e : Fin n ≃ ι × Fin m) {P : Matrix (Fin n) (Fin n) ℝ}
    (hPP : Pᵀ * P = 1) (𝒯 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (h : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ,
      ∀ V ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, ∀ M ∈ 𝒯,
        framedTurn e P U * M * (framedTurn e P V)ᵀ ∈ 𝒯)
    (hne : 𝒯 ≠ ⊥) : m * m ≤ Module.finrank ℝ 𝒯 := by
  let 𝒯' := 𝒯.map (inFrame e P)
  have hone : (1 : Matrix (Fin m) (Fin m) ℝ) ∈
      Matrix.specialOrthogonalGroup (Fin m) ℝ := one_mem_rotations
  have hleft : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, ∀ T ∈ 𝒯',
      blockTurn ι U * T ∈ 𝒯' := by
    rintro U hU _ ⟨M, hM, rfl⟩
    refine ⟨framedTurn e P U * M * (framedTurn e P 1)ᵀ, h U hU 1 hone M hM, ?_⟩
    simp only [inFrame_framedTurn_mul e hPP, Matrix.transpose_one, blockTurn_one,
      Matrix.mul_one]
  have hright : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, ∀ T ∈ 𝒯',
      T * blockTurn ι U ∈ 𝒯' := by
    rintro U hU _ ⟨M, hM, rfl⟩
    refine ⟨framedTurn e P 1 * M * (framedTurn e P Uᵀ)ᵀ,
      h 1 hone _ (transpose_mem_rotations hU) M hM, ?_⟩
    simp only [inFrame_framedTurn_mul e hPP, blockTurn_transpose,
      Matrix.transpose_transpose, blockTurn_one, Matrix.one_mul]
  have hne' : 𝒯' ≠ ⊥ := by
    intro hbot
    apply hne
    rw [Submodule.eq_bot_iff] at hbot ⊢
    intro M hM
    have h0 : inFrame e P M = 0 :=
      hbot (inFrame e P M) (Submodule.mem_map_of_mem hM)
    exact inFrame_injective e hPP (by simpa using h0)
  have hdim := block_heart hm 𝒯' hleft hright hne'
  have hfin : Module.finrank ℝ 𝒯' = Module.finrank ℝ 𝒯 :=
    (Submodule.equivMapOfInjective _ (inFrame_injective e hPP) 𝒯).finrank_eq.symm
  calc m * m ≤ Module.finrank ℝ 𝒯' := hdim
    _ = Module.finrank ℝ 𝒯 := hfin

/-- Every rotation on both sides forces more than `n + 1` dimensions. -/
theorem spread_of_rotations (hn : 3 ≤ n)
    {𝒯 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (h : TwoSided (so n) 𝒯)
    (hne : 𝒯 ≠ ⊥) : n + 1 < Module.finrank ℝ 𝒯 := by
  have hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ T ∈ 𝒯,
      R * T ∈ 𝒯 := by
    intro R hR T hT
    simpa [Matrix.transpose_one, Matrix.mul_one] using
      h R hR 1 one_mem_rotations T hT
  have hR : ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ T ∈ 𝒯,
      T * S ∈ 𝒯 := by
    intro S hS T hT
    simpa [Matrix.one_mul, Matrix.transpose_transpose] using
      h 1 one_mem_rotations _ (transpose_mem_rotations hS) T hT
  have htop := invariant_subspace_is_everything hn 𝒯 hL hR hne
  have hcard : Module.finrank ℝ 𝒯 = n * n := by
    rw [htop, finrank_top, Module.finrank_matrix]
    simp
  rw [hcard]
  have h2 : 2 ≤ n := by omega
  have hmul : n * 2 ≤ n * n := Nat.mul_le_mul_left n h2
  exact Nat.lt_of_lt_of_le (by omega) hmul

/-- The hypotheses of `spread_of_rotations` hold for the space of all tables. -/
theorem spread_of_rotations_witness (hn : 3 ≤ n) :
    TwoSided (so n) ⊤ ∧
      (⊤ : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) ≠ ⊥ := by
  refine ⟨fun _ _ _ _ _ _ => Submodule.mem_top, ?_⟩
  intro h
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    have hm : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ (⊥ : Submodule ℝ _) := by
      rw [← h]
      exact Submodule.mem_top
    exact (Submodule.mem_bot _).mp hm
  have i : Fin n := ⟨0, by omega⟩
  have hii := congr_fun (congr_fun h1 i) i
  simp [Matrix.zero_apply] at hii

/-- A real rotation, read as a complex matrix, is special unitary, and `realify`
of it is the block turn `1 ⊗ V`. -/
theorem realify_blockTurn {V : Matrix (Fin 3) (Fin 3) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    V.map (algebraMap ℝ ℂ) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
      realify (V.map (algebraMap ℝ ℂ)) = blockTurn (Fin 2) V := by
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

/-- `TurnsFromTransitivity` implies the spread statement for even `n` at least 4.
Case 1 is `spread_of_rotations`. Case 2 is `framed_tables_bound` at `m = 3`. -/
theorem spreadAt_of_turnsFromTransitivity (hTT : TurnsFromTransitivity) (hn : Even n)
    (h4 : 4 ≤ n) : PoleTurnsSpreadAt n hn := by
  intro 𝒢 h𝒢 𝒯 htwo hne
  rcases hTT n 𝒢 hn h𝒢 with hSO | ⟨e, P, hPP, hU⟩
  · have htwo' : TwoSided (so n) 𝒯 := by
      intro R hR S hS M hM
      exact htwo R (hSO R hR) S (hSO S hS) M hM
    have hlt := spread_of_rotations (by omega) htwo' hne
    constructor <;> omega
  · have hn6 : n = 6 := by simpa using Fintype.card_congr e
    subst hn6
    have hturn : ∀ V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        framedTurn e P V ∈ poleTurns 𝒢 := by
      intro V hV
      have hv := realify_blockTurn hV
      rw [framedTurn, ← hv.2]
      exact hU _ hv.1
    have hframe : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ∀ V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ M ∈ 𝒯,
          framedTurn e P U * M * (framedTurn e P V)ᵀ ∈ 𝒯 := by
      intro U hU V hV M hM
      exact htwo _ (hturn U hU) _ (hturn V hV) M hM
    have h9 := framed_tables_bound (m := 3) (by norm_num) e hPP 𝒯 hframe hne
    constructor <;> omega

/-- The spread input that `TurnsFromTransitivity` supplies. -/
theorem spread_input_of_turnsFromTransitivity (hTT : TurnsFromTransitivity)
    (hn : Even n) : 4 ≤ n → PoleTurnsSpreadAt n hn :=
  spreadAt_of_turnsFromTransitivity hTT hn

/-- Counting makes `n` even, as in `bit_has_three_dimensions_of_transitive`. -/
theorem even_of_bit_count (K : ℕ → ℕ)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b) (hK : K 2 = n + 1 + 1) :
    Even n ∧ ∃ r : ℕ, 1 ≤ r ∧ n + 1 + 1 = 2 ^ r := by
  obtain ⟨r, hr1, hr, -⟩ := bit_dimension K hmul hmono (n + 1) hK
  refine ⟨?_, r, hr1, hr⟩
  have h2r : Even (2 ^ r) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  rw [← hr] at h2r
  have : Even (n + 2) := by simpa [add_assoc] using h2r
  exact (Nat.even_add.mp this).mpr even_two

/-- `n + 1 ≤ 3` from the spread statement, for even `n`. If `4 ≤ n`, a two-sided
copy of the tables cannot have dimension `n` or `n + 1`. Otherwise `n ≤ 2`. -/
theorem link_needs_three_of_spread (hn : Even n)
    (hS : 4 ≤ n → PoleTurnsSpreadAt n hn) (𝒮 : Set (Pair n))
    (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) (hG : BitGroup 𝒢)
    (hloc : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A *ᵥ pole n = pole n → B *ᵥ pole n = pole n →
      ∀ ω ∈ 𝒮, localPair A B ω ∈ 𝒮)
    (hP : Nonneg 𝒮)
    (hA3 : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1) : n + 1 ≤ 3 := by
  by_cases h4 : 4 ≤ n
  · obtain ⟨hcore, hsub⟩ := hG.core
    set C := closure (pathComponentIn 𝒢 (1 : Matrix (Coord n) (Coord n) ℝ))
    have hL : ∀ R ∈ poleTurns C, ∀ S ∈ poleTurns C, ∀ ω ∈ 𝒮,
        turn R S ω ∈ 𝒮 := by
      intro R hR S hS ω hω
      rw [turn_eq_localPair]
      exact hloc _ (hsub hR) _ (hsub hS) (aboutPole_mulVec_pole R)
        (aboutPole_mulVec_pole S) ω hω
    have htwo : TwoSided (poleTurns C) (tables 𝒮) :=
      fun R hR S hS M hM => tables_mul_mem hP hL hR hS hM
    have hb := tables_bounds hP hA3
    have hne : tables 𝒮 ≠ ⊥ := by
      intro hbot
      have hlow := hb.1
      rw [hbot, finrank_bot] at hlow
      omega
    have hdim := hS h4 C hcore (tables 𝒮) htwo hne
    omega
  · rcases hn with ⟨k, hk⟩
    subst hk
    have hk1 : k ≤ 1 := by omega
    interval_cases k <;> omega

/-- The same bound, taking the spread input from `TurnsFromTransitivity`. -/
theorem link_needs_three_of_spread_from_hTT (hTT : TurnsFromTransitivity)
    (𝒮 : Set (Pair n)) (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) (hG : BitGroup 𝒢)
    (hloc : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A *ᵥ pole n = pole n → B *ᵥ pole n = pole n →
      ∀ ω ∈ 𝒮, localPair A B ω ∈ 𝒮)
    (hP : Nonneg 𝒮)
    (hA3 : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1)
    (hn : Even n) : n + 1 ≤ 3 :=
  link_needs_three_of_spread hn (spreadAt_of_turnsFromTransitivity hTT hn) 𝒮 𝒢 hG
    hloc hP hA3

/-- Three dimensions from the spread statement and the count. Evenness is read
off `Counting.bit_dimension`, not taken as a separate hypothesis. -/
theorem bit_has_three_dimensions_of_spread
    (hS : ∀ (hn : Even n), 4 ≤ n → PoleTurnsSpreadAt n hn) (𝒮 : Set (Pair n))
    (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) (hG : BitGroup 𝒢)
    (hloc : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A *ᵥ pole n = pole n → B *ᵥ pole n = pole n →
      ∀ ω ∈ 𝒮, localPair A B ω ∈ 𝒮)
    (hP : Nonneg 𝒮)
    (hA3 : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1)
    (K : ℕ → ℕ) (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b) (hK : K 2 = n + 1 + 1) :
    n + 1 = 3 := by
  obtain ⟨heven, r, -, hr⟩ := even_of_bit_count K hmul hmono hK
  have h3 := link_needs_three_of_spread heven (hS heven) 𝒮 𝒢 hG hloc hP hA3
  exact (three_of_counting h3 (two_le_of_bitGroup hG) hr).1

/-- The same, with nonnegative weights and the subspace conditions in the form used by `TwoBits`. -/
theorem bit_has_three_dimensions_of_spread_pairs
    (hS : ∀ (hn : Even n), 4 ≤ n → PoleTurnsSpreadAt n hn) (𝒮 : Set (Pair n))
    (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) (hG : BitGroup 𝒢)
    (hloc : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A *ᵥ pole n = pole n → B *ᵥ pole n = pole n →
      ∀ ω ∈ 𝒮, localPair A B ω ∈ 𝒮)
    (hprod : ∀ ω ∈ 𝒮, ∀ e f : Rule n, IsMeasurement e → IsMeasurement f →
      0 ≤ odds ω e f)
    (hA3 : SharedIsBit 𝒮) (K : ℕ → ℕ)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b) (hK : K 2 = n + 1 + 1) :
    n + 1 = 3 :=
  bit_has_three_dimensions_of_spread hS 𝒮 𝒢 hG hloc (weight_nonneg_of_products hprod)
    (sharedBit_dimension hA3) K hmul hmono hK

/-- `TurnsFromTransitivity` still gives three dimensions, through the spread. -/
theorem bit_has_three_dimensions_of_spread_from_hTT (hTT : TurnsFromTransitivity)
    (𝒮 : Set (Pair n)) (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) (hG : BitGroup 𝒢)
    (hloc : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A *ᵥ pole n = pole n → B *ᵥ pole n = pole n →
      ∀ ω ∈ 𝒮, localPair A B ω ∈ 𝒮)
    (hP : Nonneg 𝒮)
    (hA3 : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1)
    (K : ℕ → ℕ) (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b) (hK : K 2 = n + 1 + 1) :
    n + 1 = 3 :=
  bit_has_three_dimensions_of_spread
    (fun hn h4 => spreadAt_of_turnsFromTransitivity hTT hn h4) 𝒮 𝒢 hG hloc hP hA3 K
    hmul hmono hK

/-- At `n = 2` the spread hypothesis is vacuous, and the qubit meets the rest. -/
theorem qubit_spread_hypotheses :
    (∀ hn : Even 2, 4 ≤ 2 → PoleTurnsSpreadAt 2 hn) ∧
      BitGroup rotationsThree ∧
      (∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree, A *ᵥ pole 2 = pole 2 →
        B *ᵥ pole 2 = pole 2 → ∀ ω ∈ qubitShared, localPair A B ω ∈ qubitShared) ∧
      Nonneg qubitShared ∧
      Module.finrank ℝ (vectorSpan ℝ (sharedBit qubitShared)) = 2 + 1 ∧
      CountMultiplies Kcomplex ∧ CountIncreases Kcomplex ∧
      Kcomplex 2 = 2 + 1 + 1 :=
  ⟨fun _ h => absurd h (by omega), rotations_bitGroup, qubitShared_local,
    qubitShared_weight_nonneg, finrank_qubitShared, complex_multiplies,
    complex_increases, rfl⟩

/-- The qubit has three dimensions, with no cited input. -/
theorem qubit_bit_has_three_dimensions : 2 + 1 = 3 :=
  bit_has_three_dimensions_of_spread (n := 2) (fun _ h => absurd h (by omega))
    qubitShared rotationsThree rotations_bitGroup qubitShared_local
    qubitShared_weight_nonneg finrank_qubitShared Kcomplex complex_multiplies
    complex_increases rfl

end FromAxioms.Spread
