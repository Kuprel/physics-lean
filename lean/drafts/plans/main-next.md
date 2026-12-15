# Plan main-next: after the pair step (bridge, dynamics, any number of levels)

**B1 through B4, D1, W1 and W2 are installed. D3 is next.** The sketches below record
the design. See [PairTables](../../FromAxioms/PairTables.lean) for the
weighted equivalence, [QubitFromModel](../../FromAxioms/QubitFromModel.lean)
for the hypotheses and [QuantumSystems](../../FromAxioms/QuantumSystems.lean)
for the quantum example. The latter uses [QuantumReadings](../../FromAxioms/QuantumReadings.lean).
The three-dimensional rotation result is proved directly in SphereThree.
[SphereRecovery](../../FromAxioms/SphereRecovery.lean) proves the higher
sphere classification and applies it in `bit_dimension` and `pair_states`.

The four pair milestones in [the pair plan](../pairs/PLAN.md) are installed.
`PairStates.pair_is_two_qubits` gives two alternatives under named inputs.
Either the triples are the two-qubit states or they become those states after a
mirror on the second factor. Keep that choice explicit throughout.

1. B1 to B4 identify the bit, its count and its pair in a single model.
2. D1 supplies the remaining pair hypotheses. W1, W2 and D3 identify the
   reversible changes in the chosen pair coordinates.
3. N1 to N5 prove the finite-level result under explicit matrix hypotheses.
   N6a builds those coordinates from tables. N6b applies the result to the model.

Allow roughly 100 hours, subject to the compatibility proof in N6a. The signatures
below are design sketches. Check each against the installed library and give a
complex quantum witness for each set of physical hypotheses.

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
  with the dimension omitted and transitivity supplied by A4Paths;
* a family `F : ℕ → StateCount.System` with `h2 : LocalTables (F a) (F b) (F (a*b))`,
  `h3 : ProperFace (F m) (F (m+1))` and `C : WeightedChart (F 2) S`, so that `F 2` is this
  bit and `F 4` is its pair.

From that model it builds `n`, `𝒮`, `𝒢` and `K`. The facts `hn` and `K 2 = n + 2` are then
consequences: `n` is defined from `finrank V` and `K := StateCount.K F`.

### Inputs at the level of the model

* `A4Paths ρ S` is the project's continuous reading of A4, as in
  `AffineBit.SmoothlyTransitive` and Hardy Axiom 5. MM Requirement 4 gives
  transitivity alone. Forgetting the path supplies that weaker statement.
* `LocalOddsNonneg C L` requires nonnegative product odds on the cone of
  `F 4` for every pair of affine effects of the bit (A2 and A5).
* `PairAction` supplies a group acting linearly and reversibly on weighted
  preparations of `F 4`, preserving its cone and total weight. B2 proves convexity and
  the affine restriction. D1 averages on the compact closure of the
  normalized states and proves interior from the available product states. Deriving the action itself from operational
  transformations remains a separate obligation.
* `LocalChanges` requires, for each g and h, one element of that group whose
  action on **all** tables is the tensor product of their weighted lifts.
  Mere closure of the state set under local changes is insufficient.
* `PairFaceIsBit` supplies a weight-preserving `ProperFace (F 2) (F 4)` for the
  effect 01 + 10 of a separating binary test. Include its pure yes state and
  a no state. This is additional A3 data. The consecutive faces h3 need not
  select this face. Keep B5-2 open for the relation to h3 and sure-yes uniqueness.

### B1. [BitCoords.lean](../../FromAxioms/BitCoords.lean) (installed)

Given h2, h3, a weighted chart C, a pure state a₀ and the bit hypotheses
with `A4Paths`, `exists_coord_chart` derives positive dimension from
`StateCount.dimension_choices`. It uses `BitChart.exists_chart`, a reflection
and `SharedBall.ballCoords` to send the center to zero and a₀ to the pole.
It returns n, the affine equivalence K, the center, `finrank ℝ V = n + 1`,
`StateCount.K F 2 = n + 2` and the group in `Turns.BitGroup`.
`coordMatrix_mulVec` transports the action through K.

`ruleOf` is a linear equivalence from coordinate rules to affine functionals.
Use `ruleOf_apply`, `ruleOf_sure`, `isMeasurement_iff` and `ruleOf_yes_pole`
to transport tests in B2. The single-bit example is `qubit_coord_chart`.
B4 checks locality on the pair with SO(3).

### B2. `lean/FromAxioms/PairTables.lean` from the tables of `F 4` to triples (installed)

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
theorem pairStates_local (hloc : LocalChanges ρ C L action) : ∀ g h : G, ∀ ω ∈ pairStates,
    Turns.localPair (coordMatrix ρ K g) (coordMatrix ρ K h) ω ∈ pairStates
theorem pairTriple_injOn : Set.InjOn pairTriple {z | z ∈ (F 4).cone ∧ pairOdds z 1 1 = 1}  -- uses L.separates
theorem sharedIsBit_of_properFace (hA3 : PairFaceIsBit C L) : TwoBits.SharedIsBit pairStates  -- B5-2 link
```

`odds_pairTriple` follows from `TwoBits.odds_tripleOf`. `pairTriple_injOn` holds because
`ruleOf K` is onto the affine rules, so the triple reads `homog e ⊗ homog f` on a basis of
the dual of the tensor product (`LocalTables.onto` supplies the span). In `sharedIsBit_of_properFace`
the map is `pairTriple ∘ embed ∘ C⁻¹ ∘ (1, ·) ∘ K⁻¹`. `TwoBits.mem_sharedBit_iff_odds`
together with `ruleOf_yes_pole` turns "the effect is zero" into "never `01` or `10`".

Use the constant-one affine rule `AffineMap.const ℝ V 1` for the weight.
Prove the full map z ↦ (weight z, pairTriple z) is a linear equivalence
using the table and weighted-chart equivalences on the spans. Restrict the
transported action to weight one to obtain affine equivalences of triples.
Define the group as the **image of this action**. Prove identity, composition,
inverse, and membership of both local changes from `LocalChanges`. After D1
fixes zero, pass to the linear parts. Use two qubits as the B4 witness.

### B3. `lean/FromAxioms/QubitFromModel.lean`: assembly (installed)

`QubitFromModel.Model` collects the single-bit assumptions, counted family,
weighted chart, agreement face, nonnegative local odds and pair action.
`model_meets_pair_hypotheses` produces one chart with all these properties.
The dimension match follows from `StateCount.count_bit`. The exclusion
of dimensions above three uses either `TurnsFromTransitivity` or the
weaker `Spread.PoleTurnsSpreadAt` for even n at least four.

`bit_is_the_bloch_ball_of_model` derives the Bloch ball and its trace rule.
`pair_step_inputs_of_model` supplies the pair hypotheses including both
pole products and every pair of local rotations. Once the dimension is
three, `SphereThree.rotationsThree_subset` proves that all rotations are
available without a classification. D1 supplies the invariant form, fixed center and classical
permutations under the face extension condition. Reachability of all
extreme states from 00 remains an explicit assumption. Keep both alternatives in `PairStates.pair_is_two_qubits`.

### B4. `lean/FromAxioms/QuantumSystems.lean` (installed)

The model uses `QuantumCone.quantumSystem`, `quantumTables`, `quantumFace`
and `BitCoords.blochChart`. `QuantumReadings.readings_trace` identifies
the readings on the weighted span. `QuantumSystems.shared` checks the
agreement face using `ThreeDimensions.onMatching_posSemidef_iff`.
Compactness of SO(3) follows from closedness and bounds on each entry.
`local_changes` lifts a pair of rotations to a tensor product of unitaries.

`quantum_model_meets_hypotheses` checks all fields of B3 together.
`pairStates_eq` identifies the states in these coordinates with
`TwoBits.qubitPairs`. Neither theorem uses the sphere classification.

### Map and TODO after step 1

The map links B1 and B3 in `three`, B2 in `interacting-bit-dimension-bound`, and B4 in
`qubit-model-witness`. The qubit and two-qubit boxes list the corresponding
assembled theorems. B5-2 stays open until the remaining face and
uniqueness conditions are proved.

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

### D1. Installed pair result

[PairCenter](../../FromAxioms/PairCenter.lean) proves nonempty interior
and compactness of the closure. Local rotations force the fixed point to
be zero. Averaging the conjugated representation on Euclidean space gives
the invariant form. The proof keeps the model action on its original states.

[SwapCnot](../../FromAxioms/SwapCnot.lean) derives the four-outcome
version of Lemma 7. The face extension hypothesis is needed only on the
two faces with allowed outcomes {01,10} and {10,11}. On each, a reversible
change preserving the face must agree with a change mapping the larger
face excluding 00 into itself. The sum of the four products is zero.
This forces unit probability of 00 on the image of 00. Nonnegative
weights give uniqueness directly by steering, and linearity fixes the
fourth product.

[PairFromModel](../../FromAxioms/PairFromModel.lean) assembles the model
theorem under this extension rule and reachability from 00. It retains both
charts. [QuantumChanges](../../FromAxioms/QuantumChanges.lean) checks these
conditions for the actual B4 group by extending an invariant unitary block
by the identity. [CountedTurns](../../FromAxioms/CountedTurns.lean) supplies
an alternative proof using the block test in dimensions left by the count.
`SphereRecovery.counted_blocks` proves that test.

D3 still needs the restriction clause. State separately that a change
preserving the face with first bit 0 restricts there to a permitted change
of the other bit. The D1 extension proof does not establish that clause.

#### Original D1 design sketch for the later restriction clause

The signatures below are historical. Use the installed names above.

Imports `FromAxioms.Turns`, `FromAxioms.TwoBits`, `FromAxioms.AffineBit`, `FromAxioms.Averaging`,
and the merged `PairLength` (for `SwapAndCnot`).

**New named hypothesis (a reading of A3 with reversible changes).** MM Requirement 3:
"equivalence of S_{c-1} and S'_{c-1} implies that all measurements and reversible
transformations on one of them can be implemented on the other". The sentence after MM Requirement 3 is the source for changes.
Hardy Axiom 3 identifies the smaller system.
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

Here and in D3 use the image group from B2. Prove the affine and fixed-point
lemmas first, then state the following results for its linear parts.
Only the extend clause is used for Lemma 7. The restrict clause is used in D3 to rule out
antiunitaries, as MM do ("U acts as a reflection ... which contradicts Requirement 3").

```lean
theorem sure00_unique (hP : Turns.Nonneg 𝒮) (hA3 : TwoBits.SharedIsBit 𝒮) (h00 : (pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) ∈ 𝒮)
    (h11 : (-pole 2, -pole 2, Matrix.vecMulVec (-pole 2) (-pole 2)) ∈ 𝒮) : ∀ ω ∈ 𝒮, TwoBits.odds ω (yes (pole 2)) (yes (pole 2)) = 1 → ω = (pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2))
theorem fixes_others (hG : ∀ g ∈ 𝒢, g '' 𝒮 = 𝒮) (...) {g} (hg : g ∈ 𝒢)
    (hF : g '' levelFace 𝒮 {(0,1),(1,0),(1,1)} = levelFace 𝒮 {(0,1),(1,0),(1,1)})
    {a b c} (hperm : g swaps the two products a b of the face) : g ((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2))) = (pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) ∧ g c = c
theorem swapAndCnot_of_subspaceChanges (hG : ∀ g ∈ 𝒢, g '' 𝒮 = 𝒮)
    (hloc : ∀ A ∈ Turns.rotationsThree, ∀ A' ∈ Turns.rotationsThree, Turns.localPair A A' ∈ 𝒢)
    (hP : Turns.Nonneg 𝒮) (hA3 : TwoBits.SharedIsBit 𝒮) (hpp : ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) →
      (δ = 1 ∨ δ = -1) → (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2)) ∈ 𝒮) (hR3 : (SubspaceChanges 𝒮 𝒢 𝒢b).1) :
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
whole compact group of affine symmetries (`Symmetries.symmetry_compactSpace`).
Transport the triples to EuclideanSpace ℝ (Fin 15) before applying both averaging
lemmas. Pull the invariant form back, then restrict to the actual image group
to supply `hBpos` and `hBinv`.

Witness for `SubspaceChanges`: for qubits, a unitary that keeps the face `L` is block
diagonal `V ⊕ W` on `span L ⊕ span Lᶜ`. Take `g = conj (V ⊕ 1)`. For restrict, the block is
`|0⟩⟨0| ⊗ U₂`, and its rotation lies in `rotationsThree` (`PairLocal.blochPair_local`).

The installed W1 and W2 proofs use a different route from the sketches below.
StateAutomorphisms proves that the identity is fixed by comparing it with
all pure projectors. Spectral expansion then gives preservation of squares.
KadisonWigner fixes the diagonal projectors and the uniform ray, and uses a
single complex probe per row to determine the sign. PairWigner transports
both results to either chart.

### W1. `lean/FromAxioms/StateAutomorphisms.lean`: automorphisms of D_N keep overlaps (about 6 h)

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
surjection on densities maps their real span, the Hermitian matrices, onto
itself. Finite dimension gives injectivity there. Use that equivalence to
transport extreme points. Prove the general finite-dimensional representation
of affine effects by trace pairing on the Hermitian span, absorbing the
constant in the identity and testing bounds on pure states.

Extend ψ to an orthonormal basis eₖ and write the images of its projectors
as fₖ fₖᴴ. Represent the effects σ ↦ ⟨eₖ, Φ⁻¹(σ)eₖ⟩ by Eₖ. They sum to I.
Positivity and perfect discrimination imply Eₖ fₖ = fₖ and Eₗ fₖ = 0 for
l ≠ k. Self-adjointness now gives orthogonality. The fₖ form a basis, hence
Eₖ = fₖ fₖᴴ.

Taking `k` with `e_k = ψ` gives
`tr(Φ P Φ Q) = tr(P Q)` for pure `P, Q`. Pure states span the Hermitian matrices, so
linearity finishes. Cited: none. MM use eq. (44), which comes from Lemma 8. This route
does not need Lemma 8, so it also works for N levels in N4.

Witness: `Φ = conj U` and `Φ = transpose then conj U`.

### W2. `lean/FromAxioms/KadisonWigner.lean`: unitary or antiunitary (about 7 h)

```lean
theorem eq_conj_or_conj_transpose (Φ : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ)
    (hΦ : Φ '' densities ι = densities ι) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧
      ((∀ A, A.IsHermitian → Φ A = U * A * Uᴴ) ∨ (∀ A, A.IsHermitian → Φ A = U * Aᵀ * Uᴴ))
theorem conj_ne_conj_transpose [Nontrivial ι] ... : no unitary conj equals a conj-transpose on all Hermitian A (for card ι ≥ 2)
```

Proof (finite-dimensional Kadison or Wigner, linear case):

1. Take `W` with columns `f_k`, and set `Ψ = Wᴴ Φ(·) W`. Then `Ψ` fixes every `E_kk`.
2. For k ≠ l apply Ψ to the projectors onto (eₖ + eₗ)/√2 and
   (eₖ + i eₗ)/√2. W1 preserves their diagonal. Positivity kills every
   row and column outside the kl block. Subtract the fixed diagonal terms
   to see that `Ψ(E_kl + E_lk)` has zero diagonal and squared Hilbert-Schmidt
   norm 2. So it is `a E_kl + ā E_lk` with `|a| = 1`. `Ψ(i(E_lk - E_kl))`
   is orthogonal to it, so it is `±` the matching one, with sign `s_kl`.
3. For a triple `k, l, m`, `Ψ` of the pure states `(e_k + e_l + e_m)/√3` and
   `(e_k + i e_l + e_m)/√3` is rank one (`auto_maps_pure`). This forces the cocycle
   `a_kl a_lm = a_km`. Permuting the index carrying i gives
   `s_kl = s_lm = s_km`. Choose a base index to recover the phases
   `a_kl = e^{i(φ_k - φ_l)}`. In dimension two choose the single sign
   directly. In dimension one the action is trivial.
4. With `D = diag(e^{iφ_k})` and `U = W D`, linearity gives `Φ = conj U` on the basis
   `{E_kk, E_kl + E_lk, i(E_lk - E_kl)}` of the Hermitian matrices, or else
   `Φ = conj U ∘ transpose`.

How this differs from Bargmann and Kadison: linearity from the GPT framework replaces ray
geometry and Jordan-algebra theory, and no surjectivity argument on rays is needed. Cited:
none. The docstring names Bargmann 1964 and Kadison 1965 as the published statements.

### D3. `lean/FromAxioms/PairGroup.lean`: the reversible group of two qubits is PU(4) (7 to 8 h)

Imports `PairPauli`, `PairLocal`, `PairStates`, `SwapCnot`, `KadisonWigner`,
`FromAxioms.TwoQubitGroup`.

```lean
-- Normalize either branch of pair_is_two_qubits by J = id or a mirror on bit two.
-- Use J '' 𝒮 and {J ∘ g ∘ J⁻¹ | g ∈ 𝒢}. Conjugate the second bit group too.
-- Transport local rotations, the pole products, face restriction and SwapAndCnot.
def conjMap (U : M4) : Pair 2 →ₗ[ℝ] Pair 2     -- the map of PairPauli.blochPair_conj, made public
def transposeMap : Pair 2 →ₗ[ℝ] Pair 2          -- blochPair ρ ↦ blochPair ρᵀ
theorem conjMap_mul (U V : M4) : conjMap (U * V) = conjMap U ∘ₗ conjMap V
theorem pairChange_eq (g : Pair 2 →ₗ[ℝ] Pair 2) (hg : g '' qubitPairs = qubitPairs) :
    ∃ U, Uᴴ * U = 1 ∧ (g = conjMap U ∨ g = conjMap U ∘ₗ transposeMap)
theorem bitGroup_rotations (h𝒮 : 𝒮 = qubitPairs) (hloc : ∀ A ∈ 𝒢b, Turns.localPair A 1 ∈ 𝒢)
    (hG : ∀ g ∈ 𝒢, g '' 𝒮 = 𝒮) : 𝒢b ⊆ Turns.rotationsThree   -- a mirror spoils the shared pure state
theorem zz_mem (hsc : PairLength.SwapAndCnot 𝒢) (hloc ...) (hgrp ...) (h𝒮 : 𝒮 = qubitPairs) (hG ...) :
    ∀ t : ℝ, conjMap (NormedSpace.exp ((t : ℂ) • (I • (σz ⊗ₖ σz)))) ∈ 𝒢
theorem unitary_mem (...) : ∀ U : M4, Uᴴ * U = 1 → conjMap U ∈ 𝒢
theorem transpose_not_mem (hgrp : GroupLaws 𝒢) (hR3 : (SubspaceChanges 𝒮 𝒢 𝒢b).2) (hb : 𝒢b ⊆ Turns.rotationsThree) ... :
    ∀ U, conjMap U ∘ₗ transposeMap ∉ 𝒢
theorem pair_group_eq (hgrp : GroupLaws 𝒢) (...) : 𝒢 = {g | ∃ U : M4, Uᴴ * U = 1 ∧ g = conjMap U}
theorem qubitPairs_meets_group_hypotheses : (witness: 𝒢 = conjugations, 𝒢b = rotationsThree)
```

The route differs from MM. MM cite Bremner et al. (any entangling gate together with local
unitaries is universal). Here the Lemma 7 CNOT is read by `pairChange_eq` as `U` with
`U|ab⟩ = e^{iθ_ab}|a, a⊕b⟩`, that is `U = D · CNOT` with `D` diagonal. If `U` is
antiunitary, replace `t` by `-t`. Then the exact identity
`U (1 ⊗ e^{itσz}) U⁻¹ = D exp(it σz⊗σz) D⁻¹ = exp(it σz⊗σz)` puts every step of
`TwoQubitGroup.steps` into `𝒢`. Local generators come from `hloc` and
`PairLocal.blochPair_local` in the unitary-to-rotation direction. Then `TwoQubitGroup.reachable_iff` gives SU(4).
`TwoQubitGroup.unitary_eq_phase_smul_reachable` gives U(4), since a phase does not change
`conjMap`. Neither A4 continuity nor any approximation is used.

`Universal.generatedBy_iff` is not needed on this route. It would be needed if the
entangler came instead from a continuous evolution `exp(-iHt)` with `H` non-local
(`Evolution.evolution_is_exponential`). That route also needs a version of `reachable_iff`
for a general `H`, which needs every commutator to exponentiate inside a closed group
(Trotter limits, closed-subgroup theorem). Mathlib has neither, so that route is left out.
Antiunitaries are excluded as MM do it, by A3: `transposeMap` keeps the face "first bit
reads 0" and acts on it as `diag(1,1,-1)`, a mirror. The restrict clause would put the
mirror in the second bit group, forbidden by the second-factor version
of `bitGroup_rotations`. Use `conjMap_mul` and composition with the inverse
unitary conjugation to reduce every antiunitary to the transpose.

### Map and TODO after step 2

* TODO "Quantum theory and dynamics": tick **Dynamics** (name `PairGroup.pair_group_eq`).
  Its question about justifying `σz ⊗ σz` is answered by `zz_mem`. Add a line that
  `SwapAndCnot` is now proved (`SwapCnot.swapAndCnot_of_extension`).
* New boxes in data-1.js, Step 4:
  * `swap-cnot` (k 'pr'): "A3 gives a classical swap and CNOT", src `masanes2011#Lemma 7`,
    d ['interacting-bit-dimension-bound', 'A3', 'A4'], lean `SwapCnot:*`.
  * `state-automorphisms` (k 'pr'): "Reversible changes are unitary or antiunitary", src
    `bargmann1964`, `kadison1965` (add both to sources.js with the DOIs above),
    lean `StateAutomorphisms:*`, `KadisonWigner:*`.
  * `two-qubit-reversible-group` (k 'pr'): "The reversible changes of two qubits are PU(4)", src
    `masanes2011#Theorem 6`, d ['two-qubits' (pair-step box), 'swap-cnot',
    'state-automorphisms', 'A3'].
* Box `A3` lists extension and restriction as additional inputs from MM.
  State the one-factor mirror choice in `two-qubits` and `two-qubit-reversible-group`.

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

### N2. `lean/FromAxioms/GroupFromGenerators.lean`: SU(N) from one-parameter groups (6 to 8 h)

This generalizes `TwoQubitGroup.exists_nhds_one`, `tendsto_exp_inv_smul`, `reachable_iff`
and `exp_conj_mem` from M4 with fixed labels to any `ι` with a family that becomes a complex
basis of all matrices upon adjoining iI. This gives an invertible derivative.
Use the determinant argument of `exists_nhds_one` to remove the phase locally.

```lean
theorem specialUnitary_subset {H : Submonoid (Matrix ι ι ℂ)} {κ : Type*} [Fintype κ]
    (X : κ → Matrix ι ι ℂ) (hX : ∀ k, (X k)ᴴ = -X k ∧ (X k).trace = 0)
    (hbasis : ∃ b : Module.Basis (Option κ) ℂ (Matrix ι ι ℂ), b none = I • 1 ∧ ∀ k, b (some k) = X k)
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

### N4. `lean/FromAxioms/ManyBits.lean`: m bits are quantum theory on 2^m levels (about 7 h)

```lean
theorem manyBits_states_eq (hm : 2 ≤ m) (𝒮 : Set (Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ))
    (hherm : ∀ ρ ∈ 𝒮, ρ.IsHermitian ∧ ρ.trace = 1) (hconv : Convex ℝ 𝒮)
    (hprod : ∀ ρ ∈ 𝒮, ∀ E, (∀ k, (E k).PosSemidef) → 0 ≤ (ρ * piKron E).trace.re)
    (h0 : ketbra e0 e0 ∈ 𝒮) (𝒢 : Set (_ →ₗ[ℝ] _)) (hG : ∀ g ∈ 𝒢, g '' 𝒮 = 𝒮)
    (hgrp : GroupLaws 𝒢)
    (hpair : ∀ i j, i ≠ j → ∀ V : M4, Vᴴ * V = 1 → conjN (onPair i j V) ∈ 𝒢) :
    𝒮 = densities (Fin m → Fin 2) ∧ ∀ U, Uᴴ * U = 1 → conjN U ∈ 𝒢
theorem manyBits_group_eq (... + restrict clause of SubspaceChangesN) :
    restrictions of 𝒢 to the Hermitian span = restrictions of unitary conjugations
theorem manyBits_effects (hpost : EffectProcessing ...) : every affine f on 𝒮 with values in [0,1] is ρ ↦ (E * ρ).trace.re with 0 ≤ E ≤ 1,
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
"locality on tables of m factors" into `conjN (onPair i j V)` is part of N6a.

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

The last lemma handles changes only. Establish it on operational faces before
using D1 to avoid depending on the pair reconstruction. For the N5 witness
extend a unitary on the face by identity on its complement, compress a
face-preserving unitary to its invariant block, and compare compressed
effects by trace pairing.

### N6a. `lean/FromAxioms/ManyTables.lean` (at least 8 h)

Iterate the table equivalences from B2, with explicit permutations and
reassociation. Use one chosen orientation per site. For every pair prove
that its normalized chart from D3 agrees with those choices up to local
rotations and simultaneous conjugation. A mirror on just one member of a
pair changes positivity. Prove compatibility across overlapping pairs or
retain `CompatibleCharts` as an explicit condition. The two-bit disjunction
alone does not supply it.

A way to test compatibility is to label each pair ij by a sign sᵢⱼ
according to its branch. For three distinct sites prepare an arbitrary ik
state and a spectator j. Apply the unitary swap on ij in its D3 coordinates,
then discard i. On the original tables the swap either exchanges the sites
directly or exchanges them and mirrors both. The jk marginal therefore has
relative orientation sᵢⱼ sᵢₖ. A maximally entangled state distinguishes the
two orientations because its partial transpose has a negative eigenvalue.
This would give sⱼₖ = sᵢⱼ sᵢₖ. Fix the first site's sign and read the others
from its incident pairs. For two sites choose the second sign directly.

This argument needs compatible product embeddings, changes on any two
sites, and valid pair marginals after discarding. Check the table identities
on simple tensors and prove the cone statements separately. An arbitrary
family of linear table isomorphisms does not imply these properties.

Evaluate products of Pauli rules to obtain the coefficients of N1. The
all-identity coefficient is weight. Prove the chart is bijective by the
tensor basis expansion. Derive trace one, Hermiticity, product positivity
(by scaling positive factors into effects), convexity and the all-zero
preparation. Transport the model group by this chart. Use locality on
arbitrary pairs and equality on the product basis to derive N4's hpair.

### N6b. `lean/FromAxioms/QuantumTheory.lean` (about 5 h)

Choose m ≥ 2 with N ≤ 2^m. Use B1 to B4, D1, the installed pair theorem,
W1/W2, D3 and N6a to discharge N4. Identify F N with the face selected by
the first N outcomes of the complete product measurement using
`LevelIdentification`. Transport preparations, changes and effects by this
specific identification and N5. State `quantum_theory_from_axioms` for
N ≥ 1 as an affine identification of normalized states, equality of
changes **on those states** with unitary conjugations, and both directions
of the trace rule. Include the chart orientation qualification. Check
`quantum_theory_meets_axioms` with the standard quantum tables, consistent
charts, coordinate subspaces and block unitaries.

### Map and TODO after step 3

* Keep `finite-quantum-reconstruction` cited until the model-level assembly is proved.
  A conditional Hermitian result gets a separate box. Preserve `muller2021`
  and list every remaining input and the mirror qualification. Target links:
  `QuantumTheory:quantum_theory_from_axioms`, `QuantumTheory:quantum_theory_meets_axioms`,
  `ManyBits:manyBits_states_eq`, `ManyBits:manyBits_group_eq`, `AnyLevels:levelsFace_changes`,
  `ManyQubitGroup:unitary_of_two_qubit`. Rewrite x to drop "Its proof is long and is not
  formalized here" only after N6b. Keep the source for exact gate synthesis.

* Box `schrodinger-evolution`, g: "from the cited quantum theory for N levels, and that join is made
  in words" becomes the checked theorem.
* Move N1 through N6b to Checked proofs when the reconstruction includes the
  allowed measurements and their probabilities. Update the essay sentences
  in Steps 4 and 5 that call the theorem cited.

---------------------------------------------------------------------------------------

## Hypotheses to track

Each additional physical condition needs an explicit hypothesis and a witness.
The sources below motivate the readings. The compatibility condition is a
proof obligation of this approach.

| Name | Scope and basis | Quantum witness |
|---|---|---|
| A4Paths | Hardy 5, continuous bit action | rotations |
| LocalOddsNonneg | A2 and A5, MM eq. (27) | product effects |
| PairAction, GroupLaws | reversible weighted changes, compact normalized base, identity, inverses and composition | unitary conjugations |
| LocalChanges, PairLocality | locality on tables including any two sites, MM eq. (28), Appendix A | tensor with identity |
| PairFaceIsBit | A3 for the specified matching outcomes | span of 00 and 11 |
| SubspaceChanges, SubspaceChangesN | extension and restriction after MM Req. 3 | block unitaries |
| HermitianChart, ProductOdds | N4 hherm and hprod, to derive from A2 and A5 in N6a | Pauli expansion and positive product effects |
| ConsistentTables | products, permutations and discarding agree for all partitions (A2 and subsystem locality) | Kronecker products and partial trace |
| CompatibleCharts | N6a orientation consistency across sites | standard Bloch charts |
| LevelIdentification | A3 for a specified complete measurement including effects and changes | leading block |
| EffectProcessing | allowed measurements closed under classical randomized processing | spectral measurement and acceptance probabilities |

State N4's hpair separately until derived from PairLocality and D3. Identify
group elements by their action on the Hermitian span, since their extensions
to arbitrary complex matrices need not be unique. Keep `transitive-sphere-actions` cited.

## Risks

* **Dependent types in the bridge.** `finrank V = n + 1` against `Fin (n+1)` and
  `Coord n`; `F (a*b)` against `Fin a × Fin b` (`finProdFinEquiv`); `System.Space` is a
  subtype. The tensor-product reading in B2 (`TensorProduct.lift`, `LocalTables.onto` for
  the injectivity of `pairTriple`) is the most fragile part. Budget for the full equivalence.
* **`SubspaceChanges` is new.** Record both clauses separately from the
  assumptions about faces. N5 must justify specialization to the pair. If the restrict clause is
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
* **N6 assembly.** A failed orientation or locality proof leaves a conditional
  matrix result. Keep the full reconstruction cited.
