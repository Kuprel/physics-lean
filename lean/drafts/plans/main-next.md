# Plan main-next: after the pair step (bridge, dynamics, any number of levels)

Key: `main-next`. Read only. Builds on the pair step being proved in
`scratchpad/main/` (PLAN.md; PairPauli.lean, PairLocal.lean, draft PairLength.lean;
PairStates.lean is planned but not written yet). Three steps in dependency order:

1. **Bridge** (TODO "Connection · `three` to `qubit`", audit B5-2, B5-5). Milestones B1-B4.
2. **Dynamics**: MM Lemma 7 from A3, then the reversible group of two qubits is PU(4).
   Milestones D1, W1, W2, D3.
3. **Arbitrary finite capacity**: m bits, then any N by A3, then the capstone that
   turns the cited box `quantum-theory` into a checked one. Milestones N1-N6.

About 64 hours of Lean in all, 14 files, each a few hours. Every exported theorem below
names its hypotheses in full and gets a witness from complex quantum theory.

## Sources (each checked)

* Masanes and Müller, "A derivation of quantum theory from physical requirements",
  New J. Phys. 13 (2011) 063001, arXiv:1004.1483, DOI 10.1088/1367-2630/13/6/063001
  (map key `masanes2011`). The local copy `scratchpad/dl_1004_1483/paper.txt` was read for
  Requirements 1-5 (Section III), Theorem 6 and the end of Section IV I, and Lemmas 1, 3, 5,
  7, 8 of Appendix A.
* L. Hardy, "Quantum theory from five reasonable axioms", arXiv:quant-ph/0101012 (2001)
  (key `hardy2001`). Axiom 3 (Subspaces) was read in the local copy: "A system whose
  state is constrained to belong to an M dimensional subspace behaves like a system of
  dimension M."
* V. Bargmann, "Note on Wigner's theorem on symmetry operations", J. Math. Phys. 5 (1964)
  862-868, DOI 10.1063/1.1704188 (checked on Crossref). This is MM's reference [31].
* R. V. Kadison, "Transformations of states in operator theory and dynamics", Topology 3
  (1965) 177-198, DOI 10.1016/0040-9383(65)90075-3 (checked on Crossref). Its theorem is
  the affine form of Wigner's theorem, and its hypothesis is the one we have.
* A. Barenco et al., "Elementary gates for quantum computation", Phys. Rev. A 52 (1995)
  3457, arXiv:quant-ph/9503016 (checked). One-bit gates and CNOT give every U(2^n)
  exactly. N3 proves this result by another route.
* M. J. Bremner et al., "A practical scheme for quantum computation with any two-qubit
  entangling gate", Phys. Rev. Lett. 89 (2002) 247902, arXiv:quant-ph/0207072 (checked).
  This is MM's reference [33]. It is named only to say where our route differs, and is not
  used.
* Nielsen and Chuang 2010 (key `nielsen2010`, already on the map), for the textbook
  statement of exact universality.

No other citation is used. Wigner's 1931 book and Wigner's 1960 paper on antiunitary
normal form (MM ref. [32]) are not needed, because W2 replaces the normal-form argument.

---------------------------------------------------------------------------------------

## Step 1. The bridge: one model for the bit, its count and its pair

### Problem

`QubitFromPairs.bit_is_the_bloch_ball_of_pairs` takes the bit `(G, ρ, S)` in `V` and, as
separate data, a pair state set `𝒮 : Set (Pair n)`, a bit group `𝒢`, a count `K` and
`hn : finrank V = n + 1`. Nothing ties `𝒮`, `𝒢` and `K` to `S`. The TODO asks us to use the
same preparations for `StateCount` and `TwoBits`. So the bridge takes one model:

* the bit `S ⊆ V` with its group `(G, ρ)`, under the hypotheses of `BitChart.bit_is_the_bloch_ball`
  apart from the dimension;
* a family `F : ℕ → StateCount.System` with `h2 : LocalTables (F a) (F b) (F (a*b))`,
  `h3 : ProperFace (F m) (F (m+1))` and `C : WeightedChart (F 2) S`, so that `F 2` is this
  bit and `F 4` is its pair.

From that model it builds `n`, `𝒮`, `𝒢` and `K`. The facts `hn` and `K 2 = n + 2` are then
consequences: `n` is defined from `finrank V` and `K := StateCount.K F`.

### Inputs read at the level of the model (named `Prop` defs, cited)

All four are readings of A2, A4, A5 and locality on the model. None is a new physical
assumption.

* `A4Paths ρ S`: `∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ, ∃ g : G, Joined 1 g ∧ ρ g a = b`.
  This is A4 as `AffineBit.SmoothlyTransitive` states it, written for `(G, ρ)`. Source:
  MM Requirement 4 together with Hardy Axiom 5. The witness is the qubit with `G = SO(3)`.
* `LocalOddsNonneg C L`: for every `z ∈ (F 4).cone` and every two affine rules `e, f` with
  values in `[0,1]` on `S`, `0 ≤ pairOdds C L z e f`. The table of the pair holds odds of
  product measurements, and A5 puts every such rule among the measurements of a bit. This
  is a reading of A2 and A5 (MM Sections II B and IV F, eq. (27)).
* `LocalChanges ρ C L`: for every `g, h : G` and every `z ∈ (F 4).cone` there is a
  `z' ∈ (F 4).cone` with `L.table z' = TensorProduct.map (lift g) (lift h) (L.table z)`.
  A change made on one half is a change of the pair (MM eq. (28) and Lemma 8, eq. (A9)).
  The TODO and the `link-needs-three` box already use this locality, in coordinates.
* `PairFaceIsBit C L`: a `ProperFace (F 2) (F 4)` whose `effect` is the odds of `01` plus
  the odds of `10`, and whose `embed` keeps total weight. This is A3 for the pair, written
  in the same face form as `StateCount.ProperFace` (MM Requirement 3). It links two of the
  three forms of A3 (audit B5-2).

### B1. `lean/FromAxioms/BitCoords.lean`: the chart of the bit onto `Coord n` (about 4 h)

Imports `FromAxioms.BitChart`, `FromAxioms.SharedBall`, `FromAxioms.Turns`.
Reuses `BitAxioms.bit_is_a_ball_from_axioms`, `BitChart.exists_chart` (called with
`hn : finrank V = n + 1`, where `n` comes from `Module.finrank_pos` under `[Nontrivial V]`),
`BitChart.symmetry_is_isometry`, `BitChart.measurement_in_chart`, `BitChart.measurement_of_chart`,
`SharedBall.ballCoords`, `SharedBall.ballCoords_closedBall`, and the reflection
`Submodule.reflection_sub` that `SharedBall.hypotheses_of_sharedIsBit` uses to send `T a₀` to the pole.

```lean
theorem exists_coord_chart [Nontrivial V] (ρ ...) (hcont ...) (S ...) (hcomp hconv hint hS htrans hA)
    {a₀ : V} (ha₀ : a₀ ∈ S.extremePoints ℝ) :
    ∃ (n : ℕ) (K : V ≃ᵃ[ℝ] (Coord n → ℝ)) (c : V), Module.finrank ℝ V = n + 1 ∧
      K c = 0 ∧ (∀ g, ρ g c = c) ∧ K '' S = TwoBits.unitBall n ∧ K a₀ = pole n

def coordMatrix (K : V ≃ᵃ[ℝ] (Coord n → ℝ)) (g : G) : Matrix (Coord n) (Coord n) ℝ :=
  Matrix.of fun i j => K.linear (ρ g (K.linear.symm (Pi.single j 1))) i

theorem coordMatrix_mulVec (hK0 : K c = 0) (hc : ∀ g, ρ g c = c) (g) (v) :
    K (ρ g v) = coordMatrix K g *ᵥ K v
theorem coordMatrix_mul, coordMatrix_one, continuous_coordMatrix, coordMatrix_orthogonal
theorem bitGroup_of_paths (hpath : A4Paths ρ S) : Turns.BitGroup (Set.range (coordMatrix K))
def ruleOf (K) : TwoBits.Rule n ≃ₗ[ℝ] (V →ᵃ[ℝ] ℝ)   -- e ↦ fun v => TwoBits.eval e (K v)
theorem isMeasurement_iff : TwoBits.IsMeasurement e ↔ ∀ s ∈ S, 0 ≤ ruleOf K e s ∧ ruleOf K e s ≤ 1
theorem ruleOf_yes_pole : ∀ Ω0, (∀ s ∈ S, 0 ≤ Ω0 s ∧ Ω0 s ≤ 1) → Ω0 a₀ = 1 → (∃ a₁ ∈ S, Ω0 a₁ = 0) →
    ruleOf K (TwoBits.yes (pole n)) = Ω0
```

`bitGroup_of_paths` gets `closed` because `Set.range` of a continuous map on a compact
group is compact. It gets `transpose_mem` because `(coordMatrix g)ᵀ = coordMatrix g⁻¹`.
Unit vectors correspond to extreme points through `K` and
`StrictConvexSpace.extremePoints_closedBall_eq_sphere`, and a path `γ` in `G` maps to the
path `coordMatrix ∘ γ` in the range. `ruleOf_yes_pole` uses uniqueness of the separating
measurement on the ball (`Ball.born_rule_on_the_ball`, `Connections.separating_measurement`).

Witness: the qubit with `V = ℝ³`, `G = SO(3)`, `S` the closed unit ball and `a₀` the pole.
See B4 for `CompactSpace` of `SO(3)`.

### B2. `lean/FromAxioms/PairTables.lean`: from the tables of `F 4` to triples (about 5 h)

Imports `BitCoords`, `FromAxioms.StateCount`, `FromAxioms.TwoBits`. `L := h2 2 2 _ _`.

```lean
def homog (C : WeightedChart (F 2) S) (e : V →ᵃ[ℝ] ℝ) : (F 2).Space →ₗ[ℝ] ℝ  -- (t, v) ↦ t * e 0 + e.linear v
def pairOdds (z : (F 4).Space) (e f : V →ᵃ[ℝ] ℝ) : ℝ :=
  TensorProduct.lift ((LinearMap.mul ℝ ℝ).compl₁₂ (homog C e) (homog C f)) (L.table z)
def pairTriple (z) : Pair n := TwoBits.tripleOf (bilinear (e f ↦ pairOdds z (ruleOf K e) (ruleOf K f)))
def pairStates : Set (Pair n) := pairTriple '' {z | z ∈ (F 4).cone ∧ pairOdds z 1 1 = 1}

theorem odds_pairTriple (hz : pairOdds z 1 1 = 1) (e f : Rule n) :
    TwoBits.odds (pairTriple z) e f = pairOdds z (ruleOf K e) (ruleOf K f)   -- product odds agree
theorem pairTriple_product (ha : a ∈ S) (hb : b ∈ S) (hz : L.table z = C⁻¹(1,a) ⊗ₜ C⁻¹(1,b)) :
    pairTriple z = (K a, K b, Matrix.vecMulVec (K a) (K b))
theorem pairStates_products : LocalOddsNonneg C L → ∀ ω ∈ pairStates, ∀ e f, IsMeasurement e →
    IsMeasurement f → 0 ≤ TwoBits.odds ω e f
theorem pairStates_local (hloc : LocalChanges ρ C L) : ∀ g h : G, ∀ ω ∈ pairStates,
    Turns.localPair (coordMatrix K g) (coordMatrix K h) ω ∈ pairStates
theorem pairTriple_injOn : Set.InjOn pairTriple {z | z ∈ (F 4).cone ∧ pairOdds z 1 1 = 1}  -- uses L.separates
theorem sharedIsBit_of_properFace (hA3 : PairFaceIsBit C L) : TwoBits.SharedIsBit pairStates  -- B5-2 link
```

`odds_pairTriple` follows from `TwoBits.odds_tripleOf`. `pairTriple_injOn` holds because
`ruleOf K` is onto the affine rules, so the triple reads `homog e ⊗ homog f` on a basis of
the dual of the tensor product (`LocalTables.onto` supplies the span). In `sharedIsBit_of_properFace`
the map is `pairTriple ∘ embed ∘ C⁻¹ ∘ (1, ·) ∘ K⁻¹`. `TwoBits.mem_sharedBit_iff_odds`
together with `ruleOf_yes_pole` turns "the effect is zero" into "never `01` or `10`".

Witness: two qubits (B4).

### B3. `lean/FromAxioms/QubitFromModel.lean`: assembly (about 4 h)

```lean
theorem rotationsThree_subset {𝒢 : Set (Matrix (Coord 2) (Coord 2) ℝ)} (hTT : Turns.TurnsFromTransitivity)
    (hG : Turns.BitGroup 𝒢) : Turns.rotationsThree ⊆ 𝒢
theorem model_meets_pair_hypotheses (...model...) : ∃ n K, Module.finrank ℝ V = n + 1 ∧
    StateCount.K F 2 = n + 1 + 1 ∧ Turns.BitGroup (Set.range (coordMatrix K)) ∧
    (hloc for pairStates) ∧ (hprod for pairStates) ∧ TwoBits.SharedIsBit pairStates ∧
    products of poles ∈ pairStates
theorem bit_is_the_bloch_ball_of_model (BitChart hypotheses) (hpath : A4Paths ρ S)
    (hTT : Turns.TurnsFromTransitivity) (F) (h2) (h3) (C : WeightedChart (F 2) S)
    (hodds : LocalOddsNonneg C (h2 2 2 _ _)) (hloc : LocalChanges ρ C (h2 2 2 _ _))
    (hA3 : PairFaceIsBit C (h2 2 2 _ _)) :
    Module.finrank ℝ V = 3 ∧ <conclusion of BitChart.bit_is_the_bloch_ball>
theorem pair_step_inputs_of_model : ...  -- with n = 2: Turns.Nonneg pairStates, SharedIsBit,
    -- turn closure (hL), p00/p11 ∈ pairStates, ∀ A A' ∈ rotationsThree, localPair A A' keeps pairStates
```

`K 2 = n + 2` comes from `StateCount.count_bit F C hint` together with `finrank V = n + 1`.
`n + 1 = 3` comes from `Turns.bit_has_three_dimensions` with `StateCount.count_multiplies`
and `StateCount.count_increases`. `rotationsThree_subset` goes like this: by
`Turns.BitGroup.core` and `hTT` (whose first case is the only one for `n = 2`), every
`aboutPole R` lies in `𝒢`. A rotation `A` sends the pole to `u`. Some `B` in the core
also sends the pole to `u` and has determinant 1. Then `B⁻¹A = aboutPole R` by
`Turns.eq_aboutPole_of_mulVec_pole`, so `A ∈ 𝒢`. `pair_step_inputs_of_model` gives the
pair step (PairLength, PairStates) every hypothesis it takes, for the same model.

### B4. `lean/FromAxioms/QuantumSystems.lean`: witness, complex N levels as `System`s (about 5 h)

This closes the first half of audit B5-5. The second half (`affine_ball` in dimension 2 and
up) is already done by `AffineBit.ball_meets_affine_hypotheses`.

```lean
def quantumSystem (N : ℕ) : StateCount.System   -- V := selfAdjoint (Matrix (Fin N) (Fin N) ℂ), states := PSD
def quantumTables (a b) : StateCount.LocalTables (quantumSystem a) (quantumSystem b) (quantumSystem (a*b))
def quantumFace (N) : StateCount.ProperFace (quantumSystem N) (quantumSystem (N+1))  -- Universal.padLast
def blochChart : StateCount.WeightedChart (quantumSystem 2) (closedBall (0 : E3) 1)
theorem quantum_dimension_choices : ∃ r, 1 ≤ r ∧ 3 + 1 = 2 ^ r ∧ ...   -- StateCount.dimension_choices applied
theorem quantum_model_meets_hypotheses : (all hypotheses of bit_is_the_bloch_ball_of_model for
    G = SO(3) acting on ℝ³, F = quantumSystem, C = blochChart, except hTT)
```

Reused here: `Composite.local_tomography_complex` (separates), `Composite.hermitian_count`,
`Counting.hermitian_counts`, `Universal.never_last_iff_padLast`, `Universal.padLast_probability`,
`finProdFinEquiv` (to reindex `Fin (a*b)`), the Kronecker product of PSD matrices, and
`ThreeDimensions.onMatching_posSemidef_iff` for the face of `00` and `11`. The group is
`SO(3)`, not all of O(3) as in `QubitFromPairs`, because locality fails for mirrors.

### Map and TODO after step 1

* TODO: tick "Connection · `three` to `qubit`" and name `bit_is_the_bloch_ball_of_model`
  and `pair_step_inputs_of_model`. Close the parts of B5-2 and B5-5 done here.
* Box `qubit`: add `QubitFromModel:bit_is_the_bloch_ball_of_model`, `BitCoords:exists_coord_chart`,
  `BitCoords:bitGroup_of_paths`, `PairTables:odds_pairTriple`. Replace g ("The dimension of
  the chart comes from the count ... the theorem that joins them") with a sentence saying
  that the bit, its count and its pair are one model.
* Box `three`: drop "no theorem supplies that chart yet". Add `QubitFromModel:model_meets_pair_hypotheses`.
* Box `link-needs-three`: in g, "The two bits are unit balls in shared coordinates" becomes
  derived. Add `PairTables:sharedIsBit_of_properFace`, `PairTables:pairStates_local`.
* Box `A3`: g now says that `PairTables.sharedIsBit_of_properFace` derives `SharedIsBit`
  from the `ProperFace` form, and that `SwapCnot.sure00_unique` (D1) derives sure-yes
  uniqueness on the pair from `SharedIsBit`.
* Box `count`: add `QuantumSystems:quantum_dimension_choices`.
* Box `A2`: add `PairTables:odds_pairTriple`.

---------------------------------------------------------------------------------------

## Step 2. Dynamics

### Where Wigner's theorem enters, and whether it is usable

Wigner's theorem is needed in exactly one place. A reversible change of two qubits is
known only as a linear map of the 15 coordinates that maps the density matrices onto
themselves, and we need it written as conjugation by a unitary or an antiunitary. That one
fact is used twice: (a) to read the CNOT of Lemma 7 as the gate `D · CNOT` with `D`
diagonal, which gives the entangling one-parameter group, and (b) for the inclusion
𝒢 ⊆ PU(4).

The published forms are Bargmann 1964 (a ray map that is bijective and keeps
`|⟨ψ,φ⟩|²`; usable, elementary, any Hilbert space) and Kadison 1965 (affine automorphisms
of the state space, in C*-algebra generality). Both are usable as citations. Our hypothesis
is Kadison's in finite dimension: a linear map of the Hermitian matrices that maps `D_N`
onto `D_N`. In finite dimension that case has a short elementary proof, so W1 and W2 prove
it rather than cite it. With linearity, Bargmann's projective-geometry argument becomes a
phase cocycle on one fixed basis. That proof is shorter than the published ones. No named
hypothesis is needed for Wigner.

### D1. `lean/FromAxioms/SwapCnot.lean`: MM Lemma 7 from A3, and linearity (about 5 h)

Imports `FromAxioms.Turns`, `FromAxioms.TwoBits`, `FromAxioms.AffineBit`, `FromAxioms.Averaging`,
and the merged `PairLength` (for `SwapAndCnot`).

**New named hypothesis (a reading of A3 with reversible changes).** MM Requirement 3:
"equivalence of S_{c-1} and S'_{c-1} implies that all measurements and reversible
transformations on one of them can be implemented on the other". Hardy's Axiom 3 says the
same: a system constrained to an M-dimensional subspace behaves like an M-level system.
For a set `L` of the four product outcomes,
`levelFace 𝒮 L := {ω ∈ 𝒮 | ∑ ab ∈ L, odds ω (Ω a) (Ω b) = 1}`, where `Ω 0 = yes (pole 2)` and
`Ω 1 = yes (-pole 2)`.

```lean
def SubspaceChanges (𝒮 : Set (Pair 2)) (𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2))
    (𝒢b : Set (Matrix (Coord 2) (Coord 2) ℝ)) : Prop :=
  -- extend: a change of the face L, given as a change of the pair keeping it, extends to a
  -- change keeping the face of one more level (R3 applied to the face of L ∪ {c})
  (∀ L c, c ∉ L → ∀ h ∈ 𝒢, h '' levelFace 𝒮 L = levelFace 𝒮 L →
     ∃ g ∈ 𝒢, g '' levelFace 𝒮 (insert c L) = levelFace 𝒮 (insert c L) ∧ ∀ ω ∈ levelFace 𝒮 L, g ω = h ω) ∧
  -- restrict: a change keeping the face "first bit reads 0" acts on it as a change of a bit
  (∀ g ∈ 𝒢, g '' levelFace 𝒮 {(0,0),(0,1)} = levelFace 𝒮 {(0,0),(0,1)} →
     ∃ A ∈ 𝒢b, ∀ y ∈ TwoBits.unitBall 2,
       g (pole 2, y, Matrix.vecMulVec (pole 2) y) = (pole 2, A *ᵥ y, Matrix.vecMulVec (pole 2) (A *ᵥ y)))
```

Only the extend clause is used for Lemma 7. The restrict clause is used in D3 to rule out
antiunitaries, as MM do ("U acts as a reflection ... which contradicts Requirement 3").

```lean
theorem sure00_unique (hP : Turns.Nonneg 𝒮) (hA3 : TwoBits.SharedIsBit 𝒮) (h00 : pp 1 1 ∈ 𝒮)
    (h11 : pp (-1) (-1) ∈ 𝒮) : ∀ ω ∈ 𝒮, TwoBits.odds ω (yes (pole 2)) (yes (pole 2)) = 1 → ω = pp 1 1
theorem fixes_others (hG : ∀ g ∈ 𝒢, g '' 𝒮 = 𝒮) (...) {g} (hg : g ∈ 𝒢)
    (hF : g '' levelFace 𝒮 {(0,1),(1,0),(1,1)} = levelFace 𝒮 {(0,1),(1,0),(1,1)})
    {a b c} (hperm : g swaps the two products a b of the face) : g (pp 1 1) = pp 1 1 ∧ g c = c
theorem swapAndCnot_of_subspaceChanges (hG : ∀ g ∈ 𝒢, g '' 𝒮 = 𝒮)
    (hloc : ∀ A ∈ Turns.rotationsThree, ∀ A' ∈ Turns.rotationsThree, Turns.localPair A A' ∈ 𝒢)
    (hP : Turns.Nonneg 𝒮) (hA3 : TwoBits.SharedIsBit 𝒮) (hpp : ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) →
      (δ = 1 ∨ δ = -1) → pp ε δ ∈ 𝒮) (hR3 : (SubspaceChanges 𝒮 𝒢 𝒢b).1) :
    PairLength.SwapAndCnot 𝒢
theorem symmetry_fixes_zero (hcomp : IsCompact 𝒮) (hint : (interior 𝒮).Nonempty) (hconv : Convex ℝ 𝒮)
    (hloc : local rotations are symmetries of 𝒮) : ∀ g : Symmetries.Symmetry 𝒮, g.val 0 = 0
theorem exists_invariant_form (...) : ∃ B, (∀ v ≠ 0, 0 < B v v) ∧ ∀ g ∈ 𝒢, ∀ u v, B (g u) (g v) = B u v
theorem qubitPairs_meets_swap_hypotheses : ... ∧ SubspaceChanges qubitPairs conjGroup rotationsThree
```

**Proof of Lemma 7, and how it differs from MM.** For the swap, `h = localPair F F`, where
`F = diag(-1, 1, -1)` is a half-turn that sends the pole to its opposite. `h` keeps the face
`{01,10}` and exchanges `ψ01` and `ψ10`. One use of the extend clause, with `L = {01,10}`
and `c = 11`, gives `g ∈ 𝒢` that keeps `{Ω00 = 0}` and agrees with `h` on `{01,10}`.
Linearity gives `g(Σ ψab) = Σ ψab`, because `0 = Σ ψab / 4` is fixed. Apply `Ω00`: every
`g ψab` with `ab ≠ 00` lies in `{Ω00 = 0}`, so `Ω00(g ψ00) = 1`, and `sure00_unique` gives
`g ψ00 = ψ00`. Then `g ψ11 = ψ11` by subtraction. For the CNOT, take `h = localPair 1 F`,
`L = {10,11}`, `c = 01`. MM go through S2' ⊂ S3' ⊂ S2,2 and use Lemma 5 (the maximally mixed
state of S3' is `(ψ01+ψ10+ψ11)/3`) and Lemma 1 for S3'. Here the extend clause gives the
whole chain at once, and only the centre `0` of S2,2 is needed. So neither Lemma 5 nor a
Haar average over the group of the face is needed. `sure00_unique` reads A3 for the
one-outcome face from `SharedIsBit` and the strict convexity of the ball
(`BitAxioms.sureYesIsUnique_of_no_two_best_states`, `Ball.closedBall_faces_are_points`
through `SharedBall.ballCoords`).

`symmetry_fixes_zero` is MM Lemmas 1 and 3: `AffineBit.fixed_state` gives a point `p` fixed
by every symmetry. Local rotations fix `p`, so its `x` and `y` are fixed by SO(3) and its
`T` satisfies `A T Bᵀ = T` for all rotations `A, B`. Hence `p = 0`, and reversible changes
are linear. `exists_invariant_form` is MM Lemma 2: `Averaging.exists_invariant_inner` on the
compact closure of `𝒢` inside `Symmetries.Symmetry 𝒮` (`Symmetries.symmetry_compactSpace`).
These two lemmas supply `hBpos` and `hBinv` of `PairLength.reversible_keeps_length`.

Witness for `SubspaceChanges`: for qubits, a unitary that keeps the face `L` is block
diagonal `V ⊕ W` on `span L ⊕ span Lᶜ`. Take `g = conj (V ⊕ 1)`. For restrict, the block is
`|0⟩⟨0| ⊗ U₂`, and its rotation lies in `rotationsThree` (`PairLocal.blochPair_local`).

### W1. `lean/FromAxioms/StateAutomorphisms.lean`: automorphisms of D_N keep overlaps (about 4 h)

Index type `ι` with `[Fintype ι] [DecidableEq ι]`, so that `Fin 2 × Fin 2` and `Fin m → Fin 2`
apply directly. Write `densities ι := {ρ | ρ.PosSemidef ∧ ρ.trace = 1}`.

```lean
theorem extremePoints_densities : (densities ι).extremePoints ℝ = {ρ | ∃ ψ, star ψ ⬝ᵥ ψ = 1 ∧ ρ = ketbra ψ ψ}
theorem auto_maps_pure (Φ : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ) (hΦ : Φ '' densities ι = densities ι) :
    ∀ ψ, star ψ ⬝ᵥ ψ = 1 → ∃ φ, star φ ⬝ᵥ φ = 1 ∧ Φ (ketbra ψ ψ) = ketbra φ φ
theorem auto_keeps_overlap (hΦ : Φ '' densities ι = densities ι) :
    ∀ ρ ∈ densities ι, ∀ σ ∈ densities ι, (Φ ρ * Φ σ).trace = (ρ * σ).trace
```

Proof. Pure states are the extreme points: generalize `PairLocal.extremePoints_qubitPairs`
and `PairLocal.blochPair_ketbra_mem_extremePoints` to any `ι`, using
`Universal.mixture_of_pure_states` and `Universal.mixture_of_orthogonal_pure_states`. A
linear bijection of `densities` keeps extreme points, as in
`Reversible.reversible_maps_pure_to_pure`. For overlaps, put `ψ` first in an orthonormal
basis `e_k`. Their images are pure, `f_k f_kᴴ`. The functional `σ ↦ ⟨e_k|Φ⁻¹σ|e_k⟩` is
affine with values in `[0,1]` on `densities`. It is 1 at `f_k f_kᴴ` and 0 at the other
`f_l f_lᴴ`, so it equals `⟨f_k|σ|f_k⟩`. This is the trace-rule form of an effect, as in
`PairStates.measurement_trace_rule`, generalized, together with
`TwoBits.posSemidef_diag_eq_zero`. Taking `k` with `e_k = ψ` gives
`tr(Φ P Φ Q) = tr(P Q)` for pure `P, Q`. Pure states span the Hermitian matrices, so
linearity finishes. Cited: none. MM use eq. (44), which comes from Lemma 8. This route
does not need Lemma 8, so it also works for N levels in N4.

Witness: `Φ = conj U` and `Φ = transpose then conj U`.

### W2. `lean/FromAxioms/KadisonWigner.lean`: unitary or antiunitary (about 5 h)

```lean
theorem eq_conj_or_conj_transpose (Φ : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ)
    (hΦ : Φ '' densities ι = densities ι) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧
      ((∀ A, A.IsHermitian → Φ A = U * A * Uᴴ) ∨ (∀ A, A.IsHermitian → Φ A = U * Aᵀ * Uᴴ))
theorem conj_ne_conj_transpose [Nontrivial ι] ... : no unitary conj equals a conj-transpose on all Hermitian A (for card ι ≥ 2)
```

Proof (finite-dimensional Kadison or Wigner, linear case):

1. Take `W` with columns `f_k`, and set `Ψ = Wᴴ Φ(·) W`. Then `Ψ` fixes every `E_kk`.
2. For `k ≠ l`, `Ψ(E_kl + E_lk)` lives in the `kl` block (diagonal preserved by W1), has zero
   diagonal and HS norm 2. So it is `a E_kl + ā E_lk` with `|a| = 1`. `Ψ(i(E_lk - E_kl))`
   is orthogonal to it, so it is `±` the matching one, with sign `s_kl`.
3. For a triple `k, l, m`, `Ψ` of the pure states `(e_k + e_l + e_m)/√3` and
   `(e_k + i e_l + e_m)/√3` is rank one (`auto_maps_pure`). This forces the cocycle
   `a_kl a_lm = a_km` and the equal signs `s_kl = s_lm = s_km`. Hence `a_kl = e^{i(φ_k - φ_l)}`.
4. With `D = diag(e^{iφ_k})` and `U = W D`, linearity gives `Φ = conj U` on the basis
   `{E_kk, E_kl + E_lk, i(E_lk - E_kl)}` of the Hermitian matrices, or else
   `Φ = conj U ∘ transpose`.

How this differs from Bargmann and Kadison: linearity from the GPT framework replaces ray
geometry and Jordan-algebra theory, and no surjectivity argument on rays is needed. Cited:
none. The docstring names Bargmann 1964 and Kadison 1965 as the published statements.

### D3. `lean/FromAxioms/PairGroup.lean`: the reversible group of two qubits is PU(4) (about 5 h)

Imports `PairPauli`, `PairLocal`, `PairStates`, `SwapCnot`, `KadisonWigner`,
`FromAxioms.TwoQubitGroup`.

```lean
def conjMap (U : M4) : Pair 2 →ₗ[ℝ] Pair 2     -- the map of PairPauli.blochPair_conj, made public
def transposeMap : Pair 2 →ₗ[ℝ] Pair 2          -- blochPair ρ ↦ blochPair ρᵀ
theorem pairChange_eq (g : Pair 2 →ₗ[ℝ] Pair 2) (hg : g '' qubitPairs = qubitPairs) :
    ∃ U, Uᴴ * U = 1 ∧ (g = conjMap U ∨ g = conjMap U ∘ₗ transposeMap)
theorem bitGroup_rotations (h𝒮 : 𝒮 = qubitPairs) (hloc : ∀ A ∈ 𝒢b, Turns.localPair A 1 ∈ 𝒢)
    (hG : ∀ g ∈ 𝒢, g '' 𝒮 = 𝒮) : 𝒢b ⊆ Turns.rotationsThree   -- a mirror spoils the shared pure state
theorem zz_mem (hsc : PairLength.SwapAndCnot 𝒢) (hloc ...) (hgrp ...) (h𝒮 : 𝒮 = qubitPairs) (hG ...) :
    ∀ t : ℝ, conjMap (NormedSpace.exp ((t : ℂ) • (I • (σz ⊗ₖ σz)))) ∈ 𝒢
theorem unitary_mem (...) : ∀ U : M4, Uᴴ * U = 1 → conjMap U ∈ 𝒢
theorem transpose_not_mem (hR3 : (SubspaceChanges 𝒮 𝒢 𝒢b).2) (hb : 𝒢b ⊆ Turns.rotationsThree) ... :
    ∀ U, conjMap U ∘ₗ transposeMap ∉ 𝒢
theorem pair_group_eq (...) : 𝒢 = {g | ∃ U : M4, Uᴴ * U = 1 ∧ g = conjMap U}
theorem qubitPairs_meets_group_hypotheses : (witness: 𝒢 = conjugations, 𝒢b = rotationsThree)
```

The route differs from MM. MM cite Bremner et al. (any entangling gate together with local
unitaries is universal). Here the Lemma 7 CNOT is read by `pairChange_eq` as `U` with
`U|ab⟩ = e^{iθ_ab}|a, a⊕b⟩`, that is `U = D · CNOT` with `D` diagonal. If `U` is
antiunitary, replace `t` by `-t`. Then the exact identity
`U (1 ⊗ e^{itσz}) U⁻¹ = D exp(it σz⊗σz) D⁻¹ = exp(it σz⊗σz)` puts every step of
`TwoQubitGroup.steps` into `𝒢`. Local generators come from `hloc` and
`PairLocal.exists_unitary_of_rotations`. Then `TwoQubitGroup.reachable_iff` gives SU(4).
`TwoQubitGroup.unitary_eq_phase_smul_reachable` gives U(4), since a phase does not change
`conjMap`. Neither A4 continuity nor any approximation is used.

`Universal.generatedBy_iff` is not needed on this route. It would be needed if the
entangler came instead from a continuous evolution `exp(-iHt)` with `H` non-local
(`Evolution.evolution_is_exponential`). That route also needs a version of `reachable_iff`
for a general `H`, which needs every commutator to exponentiate inside a closed group
(Trotter limits, closed-subgroup theorem). Mathlib has neither, so that route is left out.
Antiunitaries are excluded as MM do it, by A3: `transposeMap` keeps the face "first bit
reads 0" and acts on it as `diag(1,1,-1)`, a mirror. The restrict clause would put the
mirror in `𝒢b`, which `bitGroup_rotations` forbids.

### Map and TODO after step 2

* TODO "Quantum theory and dynamics": tick **Dynamics** (name `PairGroup.pair_group_eq`).
  Its question about justifying `σz ⊗ σz` is answered by `zz_mem`. Add a line that
  `SwapAndCnot` is now proved (`SwapCnot.swapAndCnot_of_subspaceChanges`).
* New boxes in data-1.js, Step 4:
  * `swap-cnot` (k 'pr'): "A3 gives a classical swap and CNOT", src `masanes2011#Lemma 7`,
    d ['link-needs-three', 'A3', 'A4'], lean `SwapCnot:*`.
  * `state-automorphisms` (k 'pr'): "Reversible changes are unitary or antiunitary", src
    `bargmann1964`, `kadison1965` (add both to sources.js with the DOIs above),
    lean `StateAutomorphisms:*`, `KadisonWigner:*`.
  * `pair-group` (k 'pr'): "The reversible changes of two qubits are PU(4)", src
    `masanes2011#Theorem 6`, d ['two-qubits' (pair-step box), 'swap-cnot',
    'state-automorphisms', 'A3'].
* Box `A3`: add `SwapCnot:SubspaceChanges` as the fourth form (A3 read with changes). Its g
  says it is MM's Requirement 3 and Hardy's Axiom 3 in full, and that it is the only new
  named reading in Step 2.

---------------------------------------------------------------------------------------

## Step 3. Arbitrary finite capacity

MM's last paragraphs of Section IV I: on m gbits every two-qubit unitary is allowed, and
two-qubit unitaries generate U(2^m). So all pure states occur, every rank-one effect is
allowed, the states are the density matrices and the group is PU(2^m). A capacity N that
is not a power of two follows by A3 from a face of `S_{2^m}`.

### N1. `lean/FromAxioms/ManyBitPauli.lean`: A2 for m bits (about 5 h)

Index type `Fin m → Fin 2`. Pauli strings are given entrywise, which avoids an iterated
Kronecker product: `pauliString s x y := ∏ k, Universal.pauli4 (s k) (x k) (y k)` for
`s : Fin m → Fin 4`.

```lean
theorem trace_pauliString_mul (s t) : (pauliString s * pauliString t).trace = if s = t then 2 ^ m else 0
theorem expand_hermitian (hA : A.IsHermitian) : A = ∑ s, ((2 ^ m : ℝ)⁻¹ * (A * pauliString s).trace.re : ℂ) • pauliString s
def piKron (E : Fin m → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ  -- ∏ k, E k (x k) (y k)
theorem exists_unique_trace_rule_many (c : (Fin m → Fin 4) → ℝ) (h0 : c 0 = 1) :
    ∃! ρ, ρ.IsHermitian ∧ ρ.trace = 1 ∧ ∀ s, (ρ * pauliString s).trace.re = c s
theorem local_tomography_many : (∀ E, (∀ k, (E k).IsHermitian) → (M * piKron E).trace = 0) → M = 0
```

`trace_pauliString_mul` uses `Finset.prod_univ_sum` and `Universal.pauli4_trace`.
Witness: none needed (no hypotheses).

### N2. `lean/FromAxioms/GroupFromGenerators.lean`: SU(N) from one-parameter groups (about 4 h)

This generalizes `TwoQubitGroup.exists_nhds_one`, `tendsto_exp_inv_smul`, `reachable_iff`
and `exp_conj_mem` from M4 with fixed labels to any `ι` and any spanning family.

```lean
theorem specialUnitary_subset {H : Submonoid (Matrix ι ι ℂ)} {κ : Type*} [Fintype κ]
    (X : κ → Matrix ι ι ℂ) (hX : ∀ k, (X k)ᴴ = -X k ∧ (X k).trace = 0)
    (hspan : ∀ Y, Yᴴ = -Y → Y.trace = 0 → Y ∈ Submodule.span ℝ (Set.range X))
    (hmem : ∀ k (t : ℝ), NormedSpace.exp ((t : ℂ) • X k) ∈ H) :
    ∀ U, Uᴴ * U = 1 → U.det = 1 → U ∈ H
theorem exp_conj_mem' (hR hR' : ... ∈ H) (hRR : R * R' = 1) (hY : ∀ t, exp (t • Y) ∈ H) (t) :
    exp (t • (R * Y * R')) ∈ H
```

The proof reuses `TwoQubitGroup.hasStrictFDerivAt_list_prod_exp` (already general),
`TwoQubitGroup.exists_log_of_special_unitary` and `TwoQubitGroup.exp_special_unitary`.
Sanity check: re-derive `TwoQubitGroup.reachable_iff` as a corollary.

### N3. `lean/FromAxioms/ManyQubitGroup.lean`: two-qubit gates generate U(2^m) exactly (about 5 h)

```lean
theorem pauliString_exp_mem {H : Submonoid _} (h1 : ∀ k a (t : ℝ), exp (t • I • single-site σ_a at k) ∈ H)
    (h2 : ∀ j k, j ≠ k → ∀ t : ℝ, exp (t • I • (Z at j)(Z at k)) ∈ H) :
    ∀ s ≠ 0, ∀ t : ℝ, exp ((t : ℂ) • (I • pauliString s)) ∈ H
theorem unitary_of_two_qubit (h1) (h2) : ∀ U, Uᴴ * U = 1 → ∃ c, ‖c‖ = 1 ∧ c⁻¹ • U ∈ H
```

The proof inducts on the support of `s`. For `j ∉ supp s` and `k ∈ supp s` with
`s k ∈ {X, Y}`, `TwoQubitGroup.conj_quarter_turn` with `Q = Z_j Z_k` turns `I • P_s` into
`± I • P_{s'}`, where `s'` adds a `Z` at `j` and rotates the Pauli at `k`. Single-site
quarter turns rotate any Pauli to any other (`TwoQubitGroup.pauli_turn`). Then N2 applies
to the family of all `I • P_s`, which spans su(2^m) by N1. The result is Barenco et al.
1995 (exact universality), reached by Lie generators instead of gate decompositions.

### N4. `lean/FromAxioms/ManyBits.lean`: m bits are quantum theory on 2^m levels (about 5 h)

```lean
theorem manyBits_states_eq (𝒮 : Set (Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ))
    (hherm : ∀ ρ ∈ 𝒮, ρ.IsHermitian ∧ ρ.trace = 1) (hconv : Convex ℝ 𝒮)
    (hprod : ∀ ρ ∈ 𝒮, ∀ E, (∀ k, (E k).PosSemidef) → 0 ≤ (ρ * piKron E).trace.re)
    (h0 : ketbra e0 e0 ∈ 𝒮) (𝒢 : Set (_ →ₗ[ℝ] _)) (hG : ∀ g ∈ 𝒢, g '' 𝒮 = 𝒮)
    (hgrp : 𝒢 closed under composition, contains id)
    (hpair : ∀ i j, i ≠ j → ∀ V : M4, Vᴴ * V = 1 → conjN (onPair i j V) ∈ 𝒢) :
    𝒮 = densities (Fin m → Fin 2) ∧ ∀ U, Uᴴ * U = 1 → conjN U ∈ 𝒢
theorem manyBits_group_eq (... + restrict clause of SubspaceChangesN) : 𝒢 = {conjN U | U unitary}
theorem manyBits_effects : every affine f on 𝒮 with values in [0,1] is ρ ↦ (E * ρ).trace.re with 0 ≤ E ≤ 1,
    and every such E is a post-processing of conjN U ∘ (computational-basis product measurement)
theorem densities_meet_manyBits_hypotheses   -- witness
```

Lower inclusion: N3 with `hpair` (`onPair i j V` is `V` on bits `i, j`, an `ι`-reindexing of
`V ⊗ 1`). Then every pure state is `U e0` (`PairLocal.exists_unitary_mulVec`, generalized
from `Universal.continuous_reversible_path`), and mixtures follow by
`Universal.mixture_of_pure_states`. Upper inclusion: `⟨ψ|ρ|ψ⟩ = ⟨0|g⁻¹ρ|0⟩ ≥ 0`, with
`hprod` at `E k = |0⟩⟨0|`, as in PairStates item 4. Group: W1, W2 and N4's lower inclusion.
Antiunitaries are excluded by the restrict clause (the transpose acts as a mirror on a
one-bit face).

The pair-locality hypothesis `hpair` is the axiom-level locality (a change of a two-bit
subsystem is a change of the whole) together with `PairGroup.pair_group_eq`. Rewriting
"locality on tables of m factors" into `conjN (onPair i j V)` is part of N6.

### N5. `lean/FromAxioms/AnyLevels.lean`: any number of levels by A3 (about 4 h)

```lean
def levelsFace (N) (hN : N ≤ 2 ^ m) : Set (Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)  -- never shows a level ≥ N
theorem levelsFace_eq : levelsFace N hN = padN '' densities (Fin N)      -- iterate Universal.never_last_iff_padLast
theorem levelsFace_effects : effects of the face are E_N with 0 ≤ E_N ≤ 1   -- Universal.block_effect, pad_probability_block
def SubspaceChangesN (𝒮 𝒢) : Prop     -- same reading as SwapCnot.SubspaceChanges, for Hermitian faces
theorem levelsFace_changes (hR3 : SubspaceChangesN ...) (hgrp : manyBits_group_eq ...) :
    changes of the face = {conj U_N restricted | U_N unitary}   -- block unitary V ⊕ 1, as in D1's witness
theorem subspaceChanges_pair_of_N : SubspaceChangesN (m = 2) → SwapCnot.SubspaceChanges (via blochPair)
```

The last lemma means that only one form of the A3-with-changes reading survives at the top.

### N6. `lean/FromAxioms/QuantumTheory.lean`: the capstone (about 4 h)

```lean
theorem quantum_theory_from_axioms (bit model of B3: BitChart hypotheses, A4Paths, F, h2, h3, C,
    LocalOddsNonneg, LocalChanges, PairFaceIsBit) (hTT : Turns.TurnsFromTransitivity)
    (pair and m-bit reversible groups with SubspaceChangesN; locality on subsystems) :
    ∀ N ≥ 1, ∃ (φ : the N-level system's states ≃ᵃ densities (Fin N)),
      (states = density matrices) ∧ (reversible changes = conj by U(N)) ∧
      (odds = tr(ρE) with 0 ≤ E ≤ 1, both directions)
theorem quantum_theory_meets_axioms   -- witness: complex QT (B4, Universal part 2, D1/D3/N4 witnesses)
```

The chain is: B3, then the pair step (PairLength, PairStates), then D1, then D3, then N4
for m with `2^m ≥ N`, then N5.

### Map and TODO after step 3

* Box `quantum-theory`: change k 'ci' to 'pr'. Lean:
  `QuantumTheory:quantum_theory_from_axioms`, `QuantumTheory:quantum_theory_meets_axioms`,
  `ManyBits:manyBits_states_eq`, `ManyBits:manyBits_group_eq`, `AnyLevels:levelsFace_changes`,
  `ManyQubitGroup:unitary_of_two_qubit`. Rewrite x to drop "Its proof is long and is not
  formalized here" and "This step is the largest gap". g lists the inputs left:
  `given-turns` (`TurnsFromTransitivity`, cited); product preparations; locality; the four
  model readings of B; and `SubspaceChangesN`. d becomes
  ['qubit', 'pair-group', 'A2', 'A3', 'A4', 'A5', 'given-turns']. Add src
  `barenco1995` with the identifiers above.
* Box `schrodinger`, g: "from the cited quantum theory for N levels, and that join is made
  in words" becomes the checked theorem.
* TODO: tick "Arbitrary finite capacity" and "Measurements" (also the pair-level positivity
  items, if not already ticked by the pair step). Move them to Checked proofs. Update the
  essay sentences in Steps 4 and 5 that call the theorem cited.

---------------------------------------------------------------------------------------

## Named hypotheses introduced (all `Prop` defs, never axioms)

| Name | File | Reading of | Source | Witness |
|---|---|---|---|---|
| `A4Paths` | BitCoords | A4 with paths, in (G, ρ) form | MM Req. 4; Hardy Axiom 5 | qubit, SO(3) (B4) |
| `LocalOddsNonneg` | PairTables | A2 tables hold odds; A5 on each bit | MM §II, eq. (27) | 2 qubits (B4) |
| `LocalChanges` | PairTables | locality of one-bit changes | MM eq. (28), (A9) | 2 qubits (B4) |
| `PairFaceIsBit` | PairTables | A3 for the pair, ProperFace form | MM Req. 3 | 2 qubits (B4) |
| `SubspaceChanges` / `SubspaceChangesN` | SwapCnot / AnyLevels | A3 with reversible changes | MM Req. 3 (sentence after it); Hardy Axiom 3 | D1 witness, N5 witness |

`PairLength.SwapAndCnot` (cited MM Lemma 7) stops being a hypothesis after D1.
`Turns.TurnsFromTransitivity` stays cited (separate TODO item `given-turns`).

## Risks

* **The pair step is not finished.** PairStates.lean is not written, and PairLength.lean
  fails to build at line ~936 (`qubitPairs_meets_shared_hypotheses`; see `main/out.txt`).
  D1 and D3 restate its exports exactly (`SwapAndCnot`, `states_eq_qubitPairs`,
  `measurement_trace_rule`). Any change of names or statements there must be copied here.
* **No norm instance on `Pair 2` and `Matrix`.** `symmetry_fixes_zero` and
  `exists_invariant_form` need normed spaces (`AffineBit.fixed_state`,
  `Symmetries.symmetry_compactSpace`, `Averaging`). Use
  `attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace` or transport to
  `EuclideanSpace ℝ (Fin 15)`. Budget 1-2 h.
* **Dependent types in the bridge.** `finrank V = n + 1` against `Fin (n+1)` and
  `Coord n`; `F (a*b)` against `Fin a × Fin b` (`finProdFinEquiv`); `System.Space` is a
  subtype. The tensor-product reading in B2 (`TensorProduct.lift`, `LocalTables.onto` for
  the injectivity of `pairTriple`) is the most fragile part. B2 may grow to 7 h.
* **`SubspaceChanges` is new.** It is MM's literal Requirement 3, but the library has read
  A3 three other ways. Reviewers may count it as a fifth input. N5's
  `subspaceChanges_pair_of_N` keeps one form at the top. If the restrict clause is
  rejected, `pair_group_eq` weakens to "PU(4) or PU(4) with the transpose", and the box
  must say so.
* **`SO(3)` as a compact topological group** is needed for the B4 witness (subtype of
  `Matrix.specialOrthogonalGroup`). A `CompactSpace` instance may be missing: prove it
  closed and bounded (about 1 h).
* **W2 cocycle bookkeeping** for general `ι` (choosing phases from a base index, and the
  rank-one test on 3 by 3 principal blocks) could take 6-7 h. Fallback: prove W2 for
  `Fin 2 × Fin 2` only (enough for D3) and defer general `ι` to N4.
* **N3 induction on Pauli strings** needs sign tracking under `conj_quarter_turn`. Signs
  do not matter because `t` ranges over ℝ, but the commutation hypotheses `Q Y Q = -Y`
  must be checked for each case.
* **N6 assembly.** Locality for m factors in table form, rewritten as `conjN (onPair i j V)`,
  is not yet designed in detail. A reduced N6 could state the N-level result from
  hypotheses at the Hermitian level (N4 and N5) and leave the table-level m-bit model to a
  later file. In that case the box stays 'pr' with that limit written in g.
* **Effects for N levels**: A5 covers bits only. "Every 0 ≤ E ≤ 1 is allowed" uses classical
  post-processing of an allowed complete measurement, which is a framework closure
  property, not an axiom. State it as such.

## Skeptic's findings, to fix before proving

A second reader checked this plan against the sources and the library and did not pass it.
Fix each point in the plan before starting its milestones.

- Citations checked, none wrong. Bargmann 1964 (DOI 10.1063/1.1704188, J. Math. Phys. 5, 862-868) and Kadison 1965 (DOI 10.1016/0040-9383(65)90075-3, Topology 3, 177-198) match Crossref. Barenco quant-ph/9503016 (PRA 52, 3457), Bremner quant-ph/0207072 (PRL 89, 247902), Hardy quant-ph/0101012 and MM 1004.1483 (NJP 13, 063001) match arXiv. MM refs [31] = Bargmann and [33] = Bremner are confirmed in the local copy. Hardy's Axiom 3 wording is confirmed in scratchpad/dl/hardy2001/paper.txt.
- MAJOR: the plan ignores the pair step's mirror case. PairLength.shared_is_qubit and PairStates item 8 (main/PLAN.md) conclude `𝒮 = qubitPairs ∨ localPair 1 (aboutPole !![1,0;0,-1]) '' 𝒮 = qubitPairs`, but D3, N4 and N6 assume `h𝒮 : 𝒮 = qubitPairs`. In the bridge both halves of F 4 use the same chart K, so the mirror cannot be removed by changing K: localPair M M sends the partially transposed set to localPair M 1 of qubitPairs, which is still partially transposed. FIX: either carry the disjunction into B3 and N6 (use chart M∘K on the second factor and say 'up to a mirror of one bit's chart'), or add a milestone that excludes the mirror case from model hypotheses. Either way the quantum-theory box g must state it.
- MAJOR: the reversible group of the pair is never tied to the model. B1-B4 build one model for the states, but D1 and D3 take `𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2)` as a free parameter. hloc (`localPair A A' ∈ 𝒢`), hgrp and SubspaceChanges are hypotheses on that arbitrary set. B2's LocalChanges only says that pairStates is closed under local changes, not that those changes are in 𝒢. So 'reversible changes = PU(N)' in N6 is a statement about a hypothesized set, which is the same kind of gap as the `hn` problem the bridge was meant to remove. FIX: in B2/B3, define the pair group from the model (a group acting on (F 4).Space, transported by pairTriple) and prove that localPair of bit-group elements belongs to it. Otherwise, say in the boxes that 𝒢 is a parameter.
- MAJOR: the claim that B5-2 is closed is too strong. The old audit text of B5-2 (git c72f167 TODO) asks for a link between StateCount.ProperFace (h3), TwoBits.SharedIsBit and the A3 half of SureYesIsUnique. PairFaceIsBit is a new ProperFace (F 2) (F 4) for the specific face Ω01+Ω10=0, not the h3 faces, whose effects are unspecified. So it adds a fourth reading of A3 and does not link the existing three. With SubspaceChanges and SubspaceChangesN there would be five or six A3 readings, against the keep-few rule. FIX: say this plainly in the A3 box and TODO and keep B5-2 partly open, or derive PairFaceIsBit and SharedIsBit from the single SubspaceChangesN face form at the top.
- MAJOR: the named-hypothesis table is incomplete. Missing: (a) N4 `hpair`, locality of a two-bit change inside m bits; (b) N4 `hherm` and `hprod`, which assume the m-bit states are already trace-one Hermitian matrices, i.e. an m-fold LocalTables/ProductPreparations model that no milestone builds; (c) N5/N6, identifying F N with the 'never level ≥ N' face of 2^m bits. h3's faces have arbitrary effects, so this needs MM Req. 3 for a complete measurement Ω1..Ωc as its own named reading. (d) Effect post-processing closure (risk 9). (e) Group closure `hgrp`. FIX: give each a named Prop with source and witness, or cut N6 to the Hermitian level and do not move quantum-theory from 'ci' to a plain 'pr'.
- N6 is not designed (risk 8), and 4 h is implausible. The table-level m-bit model, the transport of locality and the F N ↔ levelsFace link are all missing. FIX: split it into N6a, the m-bit table model (iterated LocalTables, a Pauli-string chart, transported locality; about 8 h), and N6b, the capstone. Until N6a exists, the box should say that the N-level result is proved from Hermitian-level hypotheses.
- Wrong source for A4Paths. MM Requirement 4 has no path or continuity clause: MM explicitly avoid continuity and get connectedness from their Lemma 6. FIX: cite Hardy Axiom 5 (confirmed in the local copy) and the project's A4 reading AffineBit.SmoothlyTransitive. Also drop the redundant `htrans` wherever A4Paths is assumed, since A4Paths implies it.
- B1 adds `[Nontrivial V]` without listing it as a hypothesis. FIX: derive it from the count. StateCount.dimension_choices gives finrank V = 2^r - 1 ≥ 1 from h2, h3 and C.
- Overclaimed source: 'Hardy's Axiom 3 says the same'. Hardy's Axiom 3 ('behaves like a system of dimension M') does not mention reversible transformations. FIX: cite MM's sentence after Requirement 3 for the extend and restrict clauses, and Hardy only for the face being a system of M levels.
- W1 proof gap. The sketch uses 'it is 1 at f_k f_kᴴ and 0 at the other f_l f_lᴴ' before showing that the images f_k are orthonormal. FIX: E_k := ⟨e_k|Φ⁻¹(·)|e_k⟩ are effects with Σ E_k = 1 and E_k(f_k f_kᴴ) = 1, so E_l f_k = 0 for l ≠ k, which makes the f's orthogonal and E_k = f_k f_kᴴ. This needs a general-ι effect representation (an affine [0,1] functional on D_N equals tr(Eσ) with 0 ≤ E ≤ 1), which W1 must prove itself: PairStates.measurement_trace_rule is unwritten and 4x4 only. W1 also needs Φ injective on the Hermitian matrices (a dimension argument) to build the AffineEquiv that Reversible.reversible_maps_pure_to_pure takes. Add about 2 h.
- D3 names the wrong lemma. Turning one-qubit unitaries exp(itσa)⊗1 into members of 𝒢 needs the unitary→rotation direction, PairLocal.blochPair_local, not exists_unitary_of_rotations. pair_group_eq and transpose_not_mem also need conjMap to be multiplicative and 𝒢 closed under composition and inverses (to strip conjMap U from conjMap U ∘ transposeMap). FIX: add hgrp to the signatures and prove conjMap_mul.
- D1, exists_invariant_form: 'the compact closure of 𝒢 inside Symmetry 𝒮' is not a group when 𝒢 is only a Set. FIX: average over all of Symmetries.Symmetry 𝒮 (compact by symmetry_compactSpace), so B is invariant under every symmetry and hence under 𝒢. Averaging.exists_invariant_inner and AffineBit.fixed_state need an InnerProductSpace, so transport Pair 2 to EuclideanSpace ℝ (Fin 15); a Matrix norm instance alone is not enough.
- N2's generalization is stated too broadly. TwoQubitGroup.exists_nhds_one uses the inverse function theorem on a ℂ-basis of all 16 matrices I•P_i (identity included) plus a determinant/π/2 argument. An arbitrary ℝ-spanning family of su(N) does not give an invertible derivative. FIX: state N2 for a family that, together with I•1, is a ℂ-basis of Matrix ι ι ℂ (Pauli strings qualify), and budget 6-8 h.
- D1 statements use PairLength.pp, which is `private`. FIX: write the literal triples, following the pair step's fixed-expression rule (main/PLAN.md).
- Effort estimates are low. B4 (LocalTables for every a, b by Kronecker reindexing on span subtypes, ProperFace for every N, the Bloch WeightedChart, LocalChanges via the SU(2) lift, PairFaceIsBit, compactness of SO(3)): about 9-10 h, not 5. D1 (including the SubspaceChanges witness with block unitaries for every L and c, plus the norm transport): about 8 h. D3: about 7-8 h. W2 for general ι: about 7 h. N4: about 7 h. The realistic total is about 90-100 h, not 64. FIX: re-estimate, or split B4 and D1.
- Map and risk references. Box 'two-qubits' does not exist in map/data-*.js, and the pair-step PLAN.md names no box: use the real key, or create the box in the pair step. Keep src muller2021 when rewriting the quantum-theory box. Risk 1 cites main/out.txt, which does not exist. The N5 witness listed in the table is never described in N5.
