# Sphere groups in odd ambient dimension

**Proved in Lean.** [SphereRecovery](../../FromAxioms/SphereRecovery.lean)
proves `higher_sphere_classification : G2Form.HigherSphereClassification`.
For odd ambient dimension at least five a closed connected rotation group
transitive on the unit sphere is the full rotation group, with one other
possibility in dimension seven up to an orthogonal change of coordinates.
[Exceptional](../../FromAxioms/Exceptional.lean) realizes that possibility
and identifies the stabilizer of a pole. [SphereThree](../../FromAxioms/SphereThree.lean)
handles three dimensions directly.

## From a group to its weights

[The written proof](../../../info/spheres.html) follows the construction.
[SphereLie](../../FromAxioms/SphereLie.lean) proves generation by exponentials
and evaluation onto each tangent space. [SphereCartan](../../FromAxioms/SphereCartan.lean)
constructs a maximal commuting family and proves that every nonzero root
space is a line. [SphereEigen](../../FromAxioms/SphereEigen.lean) constructs
a pole and identifies the weight lines. [SphereStrings](../../FromAxioms/SphereStrings.lean)
proves integrality and reflection using raising and lowering operators.
[SphereSpectrum](../../FromAxioms/SphereSpectrum.lean) constructs the real
planes and proves generation by the weight operators and their brackets.

## From the weights back to the group

[SphereWeights](../../FromAxioms/SphereWeights.lean) gives perpendicular
axes or six weights forming one hexagon. [SphereGroups](../../FromAxioms/SphereGroups.lean)
identifies the full group in the perpendicular case.
[SphereHexagon](../../FromAxioms/SphereHexagon.lean) computes the matrices
and brackets in the exceptional basis. [SphereFrame](../../FromAxioms/SphereFrame.lean)
proves that the bracket equations determine a unique presentation.
`SphereRecovery.recover` identifies the real connected group, and
`SphereRecovery.weight_reduction` proves the previously missing reduction.

## Applications

`turns_from_transitivity`, `nonaxial_cases`, `counted_blocks` and `spread`
in SphereRecovery discharge the mathematical inputs of the earlier proofs.
`shared_bit_bound` includes the exceptional case. `bit_dimension` derives
three dimensions from the counted model. `pair_states` keeps the face
extension, reachability and possible mirror in the two-qubit statement.
The proof map follows `rotation-weight-planes` to `transitive-sphere-actions` to `pole-stabilizers` and
`interacting-bit-dimension-bound`.

## Historical analysis

The original estimates and recommendations below predate the proof by weights.

## 1. What the library uses, and the answer to the scope question

**Who takes `hTT`.** `Turns.TurnsFromTransitivity` enters as `hTT` in exactly these theorems:
`Turns.link_needs_three_of_transitive`, `Turns.link_needs_three_of_local`,
`Turns.bit_has_three_dimensions_of_transitive`, `Turns.qubit_bit_has_three_dimensions_of_transitive`,
`Turns.bit_has_three_dimensions` (Turns.lean), and `QubitFromPairs.bit_is_the_bloch_ball_of_pairs` and
`QubitFromPairs.bloch_ball_of_pairs_example`. `Counting.lean` names it only in its docstring. On the map the only
arrow out of `transitive-sphere-actions` is `transitive-sphere-actions>interacting-bit-dimension-bound` (kind `cited`), and the 64 dependants all come
through `interacting-bit-dimension-bound`.

**What the proof does with it.** `link_needs_three_of_transitive` uses `hTT` once. It gets a set of turns about the
pole and feeds it to the table algebra:

* case 1 (`aboutPole R ∈ 𝒢` for all `R ∈ SO(n)`): `ThreeDimensions.interacting_bits_force_three_dimensions`,
  and through it `invariant_subspace_is_everything`. That lemma uses only the half turns `halfTurn` and one
  rotation with no zero entry (`exists_rotation_no_zero_entry`).
* case 2 (`n = 6`, `realify SU(3)` in a frame): restricted to real `U ∈ SO(3)` it gives the block turns
  `1 ⊗ U`, and `blocks_bound` / `block_heart` give `9 ≤ n + 1 = 7`, a contradiction.

Both cases do one thing. The tables `Turns.tables 𝒮` form a subspace of `n × n` matrices. It is closed under
`M ↦ R M Sᵀ` for turns `R`, `S` about the pole in the group, and `Turns.tables_bounds` puts its dimension in
`[n, n + 1]`. The turns force any nonzero such subspace out of that range.

**Answer.**

1. *The full classification is not needed for the counting argument, and it is not proved here.*
   The counting of Step 3 (`Counting.bit_dimension`) gives `d = n + 1 = 2^r − 1`, which is odd, so `n` is even.
   `TurnsFromTransitivity` is already stated only for even `n`. On an even-dimensional sphere the groups with
   even `d` (`Spin(7)` on `S^7`, `Spin(9)`, and the `U`, `SU`, `Sp` families) do not arise. `U(3)` on `S^5`
   and `U(4)` on `S^7` are real counterexamples to an unguarded spread statement: their pole stabilizers fix a
   tangent direction, and the tables `w vᵀ` are two-sided of dimension `n`. The TODO line asking about `Spin(7)`
   can be closed at install time: it is not needed. Do not schedule a proof of the classification.
2. *A weak sufficient form, implied by `TurnsFromTransitivity`.* It is not "strictly the weakest", and it is
   not claimed to be the weakest possible input. For even `n` with `4 ≤ n`, every nonzero subspace of `n × n`
   tables closed under `M ↦ R M Sᵀ` for the turns `R`, `S` about the pole has dimension different from `n` and
   from `n + 1`. That is what the uses need: `tables_bounds` already puts the dimension in `[n, n + 1]`.
   `Even n` is part of the hypothesis (`PoleTurnsSpreadAt`). The interface names no group. It follows from
   `TurnsFromTransitivity` by the algebra in M1 (`spreadAt_of_turnsFromTransitivity`).
3. *The 2-plane obstruction is the hard part. Do not claim there is no short proof of the fixed-vector case.*
   The algebra alone fails when the stabilizer `H` has a small invariant subspace of the tangent space:
   * A fixed tangent vector gives the `H×H`-invariant tables `Hom(V, X)` of dimension exactly `n`. Excluding
     it is the hairy-ball theorem. A short analytic proof may exist (Milnor 1978 is often cited). That
     citation was not checked, so it is not a source here, and this plan does not say the fixed-vector case
     has no short proof.
   * A 2-dimensional summand already allows an invariant table space of dimension `n`. Excluding it needs
     "no continuous field of tangent 2-planes on `S^n`, `n` even" (Steenrod 1951, book only: the section was
     not checked). That is the obstruction with no short proof in sight.

   Mathlib has no hairy ball, no Euler class, no maximal tori of compact groups, and no theorem that closed
   matrix groups are Lie groups. Isotropy irreducibility would make the algebra short (`dim ≥ n²/4 > n + 1`
   for `n ≥ 6`), but on even spheres it is no easier than the classification.
4. *The classification stays cited. No milestone proves it. No new axioms.* A Lean proof would need Cartan's
   closed-subgroup theorem, maximal tori and Weyl groups, Hopf-Samelson, then a maximal-rank list and the
   identification of `G₂`. That is well over 1000 hours. It cannot be planned as few-hour milestones.

**What the drafts do, in about 21 to 29 hours.** M1 is about 5 h, M2 is 10 to 14 h, M3 is about 6 h.

* (a) M1 states the guarded interface and proves the algebra that does not need the classification, including
  the passage from `TurnsFromTransitivity` to `PoleTurnsSpreadAt`.
* (b) M3 shrinks the cited text to the linear form in Masanes and Müller 2011, Sec. IV E, with the 2014
  linear-uniqueness appendices and Bryant's phi-stabilizer identified by a further citation. It does not
  prove that statement.
* (c) M2 proves `SU(3)` turns about a pole lie in Bryant's phi-stabilizer. The identification of that
  stabilizer with the fundamental `G₂` of the papers stays cited.

After install, the chain is `classification (cited) ⇒ TurnsFromTransitivity (proved from the citation) ⇒
PoleTurnsSpreadAt (proved) ⇒ link_needs_three`. The qubit witness (`n = 2`) needs no cited input, because
`4 ≤ 2` is false.

**How this differs from the literature.** Masanes and Müller 2011 Sec. IV E, and Masanes et al. 2014
Sec. IV F (`SO(d)`) and Sec. IV I (`G₂`), use the classification to get the whole group, then run a
Lie-algebra computation group by group. Here the group enters only through one statement about tables
(`PoleTurnsSpreadAt`), and both allowed groups are handled by one lemma (`block_heart`, with `m = n` or
`m = 3`). The polynomial check that `SU(3)` preserves Bryant's `φ` is proved in M2. That this `φ`-stabilizer
is their fundamental `G₂` is still cited.

## 2. Published sources (all checked, except where noted)

| key | reference | checked | used for |
|---|---|---|---|
| `montgomery1943` (exists) | D. Montgomery, H. Samelson, Ann. of Math. 44(3), 454-470 (1943), doi:10.2307/1968975 | Crossref metadata only. The text was not read. Do not attribute a theorem to this paper. | cited by Masanes et al. 2014 refs 30-31 and by Masanes and Müller 2011 Sec. IV E |
| `borel1949` (exists) | A. Borel, Bull. AMS 55(6), 580-587 (1949), doi:10.1090/S0002-9904-1949-09251-0 | Crossref metadata only. The text was not read. Do not attribute a theorem to this paper. | cited by those same two sources. Secondary literature says the even-sphere list was finished later; that is why these two are not cited as containing the statement |
| `masanes2014` (exists) | L. Masanes, M. P. Müller, D. Pérez-García, R. Augusiak, J. Math. Phys. 55, 122203 (2014), arXiv:1111.4060 | arXiv page | Sec. IV A: abstract list, up to topological equivalence, and the polar-decomposition passage to an orthonormal frame. Appendix A: linear actions. Appendix F.2: `G₂` linear uniqueness. Sec. IV F: `SO(d)`. Sec. IV I and Appendix F: `G₂`, with `H₁ ≅ H_{SU(3)}` |
| `masanes2011` (exists) | L. Masanes, M. P. Müller, New J. Phys. 13, 063001 (2011), arXiv:1004.1483 | arXiv page | Sec. IV E: the linear form, "for odd `d₂` the only possibility is `C₂ = SO(d₂)`, except for `d₂ = 7` where `C₂ = M G₂ Mᵀ`" |
| `bryant2006` (**new**) | R. L. Bryant, Proc. Gökova Geometry-Topology Conf. 2005, 75-109, arXiv:math/0305124 | arXiv page and PDF: (2.1), (2.2), Definition 1, §2.2, §2.3, §2.7.1 | `φ` and `G₂ = {g ∈ GL(7) : g*φ = φ}`. Schouten's theorem: compact, connected, simple. §2.3: transitive on `S^6`, stabilizer `SU(3)` (transitivity stays cited). §2.7.1 with (2.1)-(2.2): the phi-stabilizer is the fundamental representation |
| `hopfsamelson1940` (context only) | H. Hopf, H. Samelson, Comment. Math. Helv. 13, 240-251 (1940), doi:10.1007/BF01378063 | Crossref | only in the "why the 2-plane case is hard" note |
| `steenrod1951` (context only) | N. Steenrod, *The Topology of Fibre Bundles*, Princeton (1951), doi:10.1515/9781400883875 | Crossref. Section of the plane-field theorem was not checked | book only, in that note |

No further source (Borel 1950 or a modern survey) is added until its DOI and its text are both checked.

Drop `fultonharris1991#Exercise 22.27` from `transitive-sphere-actions` at install time. The exercise number was not
verified. Their `G₂` is the fundamental representation; Bryant's phi-stabilizer is tied to it only by the
cited identification above.

Checked for the M2 polynomial: in Bryant's `φ`, with the pole `e1` and `z_k = x_{2k} + i x_{2k+1}`,
`φ = e1 ∧ (e23 + e45 + e67) + Re(dz1∧dz2∧dz3)`, and the real part expands to `e246 − e257 − e347 − e356`.
`realify` uses the opposite complex structure. `SU(3)` is closed under entrywise conjugate, so M2 sends `U`
to `conj U` and renames coordinates, with no sign-flipped frame.

## 3. Named hypotheses after the change

* `Scratch.SphereGroups.PoleTurnsSpreadAt n hn` (**a weak sufficient form**, with `hn : Even n` part of the
  hypothesis). It says no nonzero two-sided table space has dimension `n` or `n + 1`. It is implied by
  `Turns.TurnsFromTransitivity` (M1). It is used only for `4 ≤ n`. It is not stated for odd `n`.
* `Scratch.SphereGroups.EvenSphereClassification` (**the only cited mathematics**, M3, not proved). The
  linear form is Masanes and Müller 2011, Sec. IV E. Masanes et al. 2014, Sec. IV A, is only up to
  topological equivalence; the linear form also uses Appendix A, Appendix F.2, and the polar decomposition.
  Montgomery-Samelson and Borel are named only as cited by Masanes et al. 2014 refs 30-31 and by Masanes and
  Müller 2011 Sec. IV E. Their texts were not read.
* `Turns.TurnsFromTransitivity` stays as it is in the library. M3 proves it from `EvenSphereClassification`.
  It is not reproved in this session. No physics theorem in the library is rewired here.

No new physics hypotheses. No new axioms. `EvenSphereClassification` is a `Prop` definition, not an axiom.

*Rejected alternative.* A Hurwitz-Radon route (Radon 1922, Abh. Math. Sem. Hamburg 1, 1-14,
doi:10.1007/BF02940576, checked) would avoid all group theory. Suppose the equator states of the shared bit have
orthogonal tables. Then 3 dimensions of such tables give two anticommuting complex structures, so `ℍ` acts and
`4 ∣ n`. That contradicts `n = 2^r − 2 ≡ 2 (mod 4)`. But it needs a new physics hypothesis (perfect correlation
in every direction for the equator of the shared bit), which A1-A5 do not give. It is against "keep the
axioms minimal", so it is not planned.

## 4. Milestones

Draft files only, under `lean/drafts/sphere-groups/`. Namespace `Scratch.SphereGroups`. Import specific
`FromAxioms.*` modules, never `FromAxioms`. Install into `lean/FromAxioms/` is later, and is not part of
these milestones.

### M1 `lean/drafts/sphere-groups/Spread.lean` (about 5 h): the guarded interface and the algebra

Imports `FromAxioms.Turns` (which brings `ThreeDimensions`, `TwoBits`, and `Counting`). Reuses
`ThreeDimensions.invariant_subspace_is_everything`, `ThreeDimensions.aboutPole_mulVec_pole` (not a `Turns`
lemma), `Turns.tables_mul_mem`, `Turns.tables_bounds`, `Turns.Nonneg`, `Turns.BitGroup.core`,
`Turns.block_heart`, `Turns.inFrame`, `Turns.inFrame_injective`, `Turns.inFrame_framedTurn_mul`,
`Turns.blockTurn_one`, `Turns.blockTurn_transpose`, `Turns.framedTurn`, `Turns.turn_eq_localPair`,
`Turns.two_le_of_bitGroup`, `ThreeDimensions.three_of_counting`, `Counting.bit_dimension`,
`TwoBits.weight_nonneg_of_products`, `TwoBits.sharedBit_dimension`, and from Mathlib
`Submodule.equivMapOfInjective`, `Module.finrank_matrix`.

`Even n` is an argument of `PoleTurnsSpreadAt`, so the statement cannot be made for odd `n`.
`spreadAt_of_turnsFromTransitivity` takes `Even n`. The dimension theorem does not take evenness from the
caller: it builds it from `Counting.bit_dimension`, as `bit_has_three_dimensions_of_transitive` does.

```lean
namespace Scratch.SphereGroups
def poleTurns (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {R | aboutPole R ∈ 𝒢}
def TwoSided (𝒦 : Set (Matrix (Fin n) (Fin n) ℝ))
    (𝒯 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∀ R ∈ 𝒦, ∀ S ∈ 𝒦, ∀ M ∈ 𝒯, R * M * Sᵀ ∈ 𝒯
/-- Even `n` is required. A weak sufficient form: no nonzero two-sided space of
dimension `n` or `n + 1`. Implied by `TurnsFromTransitivity` for `4 ≤ n`. -/
def PoleTurnsSpreadAt (n : ℕ) (_hn : Even n) : Prop :=
  ∀ 𝒢 : Set (Matrix (Coord n) (Coord n) ℝ), TransitiveRotations 𝒢 →
    ∀ 𝒯 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ), TwoSided (poleTurns 𝒢) 𝒯 → 𝒯 ≠ ⊥ →
      Module.finrank ℝ 𝒯 ≠ n ∧ Module.finrank ℝ 𝒯 ≠ n + 1
theorem framed_tables_bound (hm : 3 ≤ m) (e : Fin n ≃ ι × Fin m) {P} (hPP : Pᵀ * P = 1)
    (𝒯 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (h : ∀ U ∈ SO(m), ∀ V ∈ SO(m), ∀ M ∈ 𝒯,
      framedTurn e P U * M * (framedTurn e P V)ᵀ ∈ 𝒯) (hne : 𝒯 ≠ ⊥) :
    m * m ≤ Module.finrank ℝ 𝒯
theorem spread_of_rotations (hn : 3 ≤ n) {𝒯} (h : TwoSided (SO(n) : Set _) 𝒯) (hne : 𝒯 ≠ ⊥) :
    n + 1 < Module.finrank ℝ 𝒯
theorem realify_blockTurn {V} (hV : V ∈ SO(3)) :
    V.map (algebraMap ℝ ℂ) ∈ SU(3) ∧ realify (V.map (algebraMap ℝ ℂ)) = blockTurn (Fin 2) V
theorem spreadAt_of_turnsFromTransitivity (hTT : TurnsFromTransitivity) (hn : Even n)
    (h4 : 4 ≤ n) : PoleTurnsSpreadAt n hn
theorem link_needs_three_of_spread (hn : Even n) (hS : 4 ≤ n → PoleTurnsSpreadAt n hn) …
    : n + 1 ≤ 3
theorem bit_has_three_dimensions_of_spread
    (hS : ∀ (hn : Even n), 4 ≤ n → PoleTurnsSpreadAt n hn) … : n + 1 = 3
theorem bit_has_three_dimensions_of_spread_pairs (hS : …) … : n + 1 = 3
theorem qubit_spread_hypotheses : (∀ hn : Even 2, 4 ≤ 2 → PoleTurnsSpreadAt 2 hn) ∧ …
theorem qubit_bit_has_three_dimensions : 2 + 1 = 3
```

Proof of `link_needs_three_of_spread`. Let `C = closure (pathComponentIn 𝒢 1)`, from `BitGroup.core`. For
`R`, `S` in `poleTurns C`, `hloc` and `ThreeDimensions.aboutPole_mulVec_pole` give the hypothesis of
`tables_mul_mem`. So `TwoSided (poleTurns C) (tables 𝒮)`. `tables_bounds` gives `n ≤ dim ≤ n + 1`, and
`tables 𝒮 ≠ ⊥` when `n ≥ 1`. If `4 ≤ n`, then `hS` says the dimension is neither `n` nor `n + 1`. Otherwise
`n` is even and `n ≤ 2`, so `n + 1 ≤ 3`.

`bit_has_three_dimensions_of_spread` obtains `r` from `Counting.bit_dimension`, sets
`heven : Even n` from `d + 1 = 2 ^ r`, and calls `hS heven`. The qubit passes
`fun _ h => absurd h (by omega)`, because `4 ≤ 2` is false. No cited input.

Rewiring `Turns.lean` and `QubitFromPairs.lean` so the library theorems take `hS` is an install step. It is
not done in the draft. M1 does record that `TurnsFromTransitivity` implies the spread input
(`spread_input_of_turnsFromTransitivity`).

### M2 `lean/drafts/sphere-groups/G2Form.lean` (10 to 14 h): Bryant's phi-stabilizer

Imports `FromAxioms.Turns`. Reuses `Turns.realify`, `Turns.aboutPole_mem_rotations`, `Turns.mem_rotations_iff'`,
`Turns.transpose_mem_rotations'`, `Turns.isClosed_rotations`, and the real-matrix block proved in M1 as
`realify_blockTurn`. From Mathlib: `Matrix.det_fin_three`, `Matrix.det_mul`,
`Matrix.mem_specialUnitaryGroup_iff`, `Matrix.mem_unitaryGroup_iff`, `continuous_matrix`, `isClosed_iInter`,
`isClosed_eq`.

The old 8 h estimate is too small for the trilinear identity and the complex-real dictionary. Budget
10 to 14 h. Simplify the frame: do not build a sign-flipped `bryantFrame`. `realify` is the opposite
complex structure, and `realify (SU(3))` is closed under `U ↦ conj U`, so map `U` to `conj U` and rename
coordinates without sign flips.

```lean
namespace Scratch.SphereGroups
def bryantPhi (x y z : Coord 6 → ℝ) : ℝ := -- e123+e145+e167+e246−e257−e347−e356
def g2 : Set (Matrix (Coord 6) (Coord 6) ℝ) :=
  {g | g ∈ Matrix.specialOrthogonalGroup (Coord 6) ℝ ∧
       ∀ x y z, bryantPhi (g *ᵥ x) (g *ᵥ y) (g *ᵥ z) = bryantPhi x y z}
theorem g2_one_mem; theorem g2_mul_mem; theorem g2_transpose_mem; theorem isClosed_g2
theorem bryantPhi_eq_kahler (x y z) : bryantPhi x y z = t x * ω (z y) (z z) + … + (det _).re
/-- Coordinate rename only, no sign flips. `U` is sent to `conj U` before `realify`. -/
def bryantIdx : Fin 6 ≃ Fin 2 × Fin 3
/-- `SU(3)` turns about the pole lie in the phi-stabilizer (the polynomial check).
That this stabilizer is the fundamental `G₂` is cited, not proved: Bryant (2.1)-(2.2),
Schouten, §2.7.1, and Masanes et al. 2014 Appendix F.2. The `SU(3)` stabilizer fact in
the papers is Sec. IV I and Appendix F, not Sec. IV F (that section is `SO(d)`). -/
theorem aboutPole_realify_mem_g2 {U} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    aboutPole (realify (conj U) renamed by bryantIdx) ∈ g2
theorem g2_ne_rotations : g2 ≠ (Matrix.specialOrthogonalGroup (Coord 6) ℝ : Set _)
```

Witness that `g2` is not all of `SO(7)`. The half turn in the `(e2, e4)` plane sends `e2 ↦ -e2` and
`e4 ↦ -e4`, so the monomial `e246` is unchanged. It does flip `e123`, `e145`, `e257`, and `e347`.
In particular `φ(g e1, g e2, g e3) = φ(e1, -e2, e3) = -1`, while `φ(e1, e2, e3) = 1`.

### M3 `lean/drafts/sphere-groups/SphereGroups.lean` (about 6 h): cite the classification, discharge `hTT`

Imports the two draft modules. Reuses `Turns.eq_aboutPole_of_mulVec_pole` (copy it if the determinant is in
the way, as `eq_aboutPole_of_orthogonal`), `ThreeDimensions.aboutPole_mulVec_pole`,
`Turns.orthogonal_dotProduct`, `ThreeDimensions.pole_dotProduct_pole`, `Turns.rotations_transitiveRotations`,
and `ThreeDimensions.aboutPole_mul_blocks` (or prove `aboutPole (R * S) = aboutPole R * aboutPole S`).

`spread_of_g2_conj` is not stated. Without a proof that `G₂` is transitive, the pole turns of a bare
conjugate `O g2 Oᵀ` are not controlled, and that transitivity stays cited (Bryant §2.3).
`rotations_classified` is not stated: it would be `rfl` and would witness nothing.
`spreadAt_of_classification` takes `(hn : Even n)`.

```lean
/-- Cited, not proved. Linear form: Masanes and Müller 2011, Sec. IV E.
Masanes et al. 2014, Sec. IV A, is up to topological equivalence; linear uniqueness
is Appendix A and Appendix F.2, plus polar decomposition. Montgomery-Samelson and
Borel appear only as cited there (2014 refs 30-31 and 2011 Sec. IV E); their texts
were not read. The `G₂` of the papers is the fundamental representation. That
Bryant's phi-stabilizer is that representation is a further citation: Bryant
(2.1)-(2.2), Schouten's theorem, §2.7.1, and Masanes et al. 2014 Appendix F.2. -/
def EvenSphereClassification : Prop :=
  ∀ (n : ℕ) (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)), Even n → TransitiveRotations 𝒢 →
    𝒢 = Matrix.specialOrthogonalGroup (Coord n) ℝ ∨
    ∃ h6 : n = 6, ∃ O : Matrix (Coord 6) (Coord 6) ℝ, Oᵀ * O = 1 ∧
      h6 ▸ 𝒢 = (fun g => O * g * Oᵀ) '' g2
theorem eq_aboutPole_of_orthogonal {B} (hB : Bᵀ * B = 1) (hp : B *ᵥ pole n = pole n) :
    ∃ P, Pᵀ * P = 1 ∧ B = aboutPole P
theorem turnsFromTransitivity_of_classification (h : EvenSphereClassification) :
    TurnsFromTransitivity
theorem spreadAt_of_classification (h : EvenSphereClassification) (hn : Even n) (h4 : 4 ≤ n) :
    PoleTurnsSpreadAt n hn
```

There is no theorem that proves `EvenSphereClassification`. Case 2 of
`turnsFromTransitivity_of_classification` uses transitivity of the given `𝒢`, which is a hypothesis, to move
`O *ᵥ pole` to the pole. It does not prove that `G₂` itself is transitive. For `U ∈ SU(3)`, M2 puts the
corresponding turn in `g2`, and conjugating by the pole-fixing factor produces `framedTurn` of `realify (conj U)`.

## 5. Witnesses

* `PoleTurnsSpreadAt` is a defined `Prop`, guarded by `Even n`. `spread_of_rotations` gives the stronger
  bound in the `SO(n)` case. The `SU(3)` case of `spreadAt_of_turnsFromTransitivity` gives `9 ≤ dim` at
  `n = 6`. Neither case is an axiom.
* The physics hypotheses are jointly satisfiable with no cited input: `qubit_spread_hypotheses` and
  `qubit_bit_has_three_dimensions`. At `n = 2`, `4 ≤ n` is false, so `hS` holds vacuously.
* `EvenSphereClassification` is not witnessed by a proof of its second case. `rotations_transitiveRotations`
  shows a group meeting `TransitiveRotations`, and `rotations_first_case` shows that the first case holds for
  that group. Nothing in Lean shows the `G₂` case occurs. Transitivity of `G₂` on `S^6` stays cited
  (Bryant 2006, §2.3). `g2_ne_rotations` only separates the phi-stabilizer from `SO(7)`, by the half-turn
  sign in §4.

## 6. Risks

* **Conjugate, not a sign frame.** `realify` uses `z = a − i b`. Sending `U` to `conj U` flips `Im`. If the
  rename `bryantIdx` still disagrees with Bryant's order, `aboutPole_realify_mem_g2` fails. Check it first on
  `U = diag(e^{iθ}, e^{−iθ}, 1)`.
* **Matching the citation.** `g2` is defined inside `SO(7)`. Bryant's Definition 1 is inside `GL(7)`, and §2.2
  says the group keeps the metric and the orientation, so the sets agree. Say this in the docstring. The
  papers' `G₂` is the fundamental representation; the phi-stabilizer equals it only by the citation in §3.
  Masanes and Müller allow any `M ∈ O(7)`, so `O` need only be orthogonal (det ±1).
* **Dependent `n = 6`.** The `h6 ▸` in `EvenSphereClassification` is awkward. Alternative: an equiv
  `Coord n ≃ Coord 6`, or `subst` before the second case. Prefer the pattern already used,
  `hn6 : n = 6 := by simpa using Fintype.card_congr e`.
* **`bryantPhi_eq_kahler`.** A trilinear identity. `ring` may be slow after `det_fin_three`. Split the `ω`
  part from the `Ω` part. This is why M2 is 10 to 14 h even with the simpler frame.
* **Nothing here removes the citation, and no milestone tries to.** Section 1 says why a proof of the
  classification is not plannable. `EvenSphereClassification` stays a cited `Prop`.
* The library files stay as they are until a later install. M1 is checked with `leanc.sh` on the draft only.

## 7. Install steps for later

Not this session. Do not edit `Turns.lean`, `QubitFromPairs.lean`, `map/sources.js`, `map/data-1.js`,
`map/formal.js`, `tools/mksources.py`, `FromAxioms.lean`, or `TODO.md` while the draft is in progress.
The plan file is already `lean/drafts/plans/turns.md`.

When a later session installs the drafts:

* Register `Spread`, `G2Form`, and `SphereGroups` in `tools/mksources.py` and import them from
  `FromAxioms.lean`. Move the files from `lean/drafts/sphere-groups/` into `lean/FromAxioms/`.
* In `Turns.lean`, the docstring of `TurnsFromTransitivity` (about lines 440-442) now cites Fulton-Harris
  Exercise 22.27. Rewrite it to Masanes and Müller 2011 Sec. IV E, Masanes et al. 2014 Sec. IV A with
  Appendices A and F.2, and Bryant (2.1)-(2.2), §2.3, and §2.7.1. After that rewrite, `fultonharris1991`
  has no users: remove its entry from `map/sources.js` (line 197).
* Point `QubitFromPairs.bit_is_the_bloch_ball_of_pairs` at `bit_has_three_dimensions_of_spread_pairs`.
  Its input becomes `hS : ∀ (hn : Even n), 4 ≤ n → PoleTurnsSpreadAt n hn`, discharged by
  `spreadAt_of_classification` when the cited `Prop` is assumed. The qubit example at `n = 2` does not
  need that `Prop`.
* `map/data-1.js`, box `transitive-sphere-actions`:
  * `t`: "Which closed groups can move every point of an even-dimensional sphere to every other".
  * `src`: `masanes2011#Section IV E`, `masanes2014#Section IV A`, `masanes2014#Appendix A`,
    `masanes2014#Appendix F.2`, `bryant2006`, and `montgomery1943` / `borel1949` only as cited by those
    papers. Drop `fultonharris1991#Exercise 22.27`.
  * `math`: the linear form from Masanes and Müller 2011 Sec. IV E. For odd `d`, `G = SO(d)`, or `d = 7` and
    `G = M G₂ Mᵀ`. The 2014 Sec. IV A list is up to topological equivalence; Appendices A and F.2 give the
    linear form. `G₂` in the papers is the fundamental representation; Bryant's phi-stabilizer is identified
    with it by Bryant (2.1)-(2.2) and §2.7.1.
  * `x`: only odd `d` is used, so `Spin(7)`, `Spin(9)`, `U`, `SU`, and `Sp` do not arise. `U(3)` on `S^5`
    is why `PoleTurnsSpreadAt` requires `Even n`. The `SU(3)` polynomial check is proved. The list of groups
    stays cited. Do not attribute a specific theorem to Montgomery-Samelson or Borel.
  * `lean`: the draft names, after they have been installed.
* `interacting-bit-dimension-bound`: the proof needs that no two-sided table space has dimension `n` or `n + 1`
  (`PoleTurnsSpreadAt`, for even `n` with `4 ≤ n`), which the cited linear form gives.
* `map/formal.js`: keep `transitive-sphere-actions>interacting-bit-dimension-bound` as `cited`.
* `map/sources.js`: add `bryant2006`. Add `hopfsamelson1940` and `steenrod1951` only if the note in §1.3
  goes on the page. Do not add Milnor until that paper is checked.
* `TODO.md`: mark the scope note done only after install, and replace the "Published · `transitive-sphere-actions`" item
  with a note that M1 to M3 narrow the citation as above, that `Spin(7)` is not needed, and that the
  classification stays cited (estimate > 1000 h). Do not schedule a proof of it.

## Resolved

- `PoleTurnsSpreadAt` had no parity guard and is false for odd `n` (`U(3)` on `S^5`, `U(4)` on `S^7`): `Even n` is now an argument of the def, `spreadAt_of_classification` takes `Even n`, and `bit_has_three_dimensions_of_spread` builds evenness from `Counting.bit_dimension`.
- Masanes et al. 2014 Sec. IV F is `SO(d)`, not `G₂`: every `G₂` citation is now Sec. IV I and Appendix F, and the comparison sentence says Sec. IV F (`SO(d)`) and Sec. IV I (`G₂`).
- `EvenSphereClassification` was called a literal statement of papers that were only metadata-checked: it is now Masanes and Müller 2011 Sec. IV E for the linear form, Masanes et al. 2014 Sec. IV A plus Appendices A and F.2, and Bryant (2.1)-(2.2) / §2.7.1 for the phi-stabilizer, with that identification cited rather than silently folded in.
- Montgomery-Samelson 1943 and Borel 1949 were cited for theorems their unread texts may not contain: they are now named only as cited by Masanes et al. 2014 refs 30-31 and Masanes and Müller 2011 Sec. IV E, with the metadata-only check recorded, and no extra survey was added.
- The half-turn witness said `e246` flips: the text now says that monomial is unchanged, and `φ(g e1, g e2, g e3) = φ(e1, -e2, e3) = -1`, while `φ(e1, e2, e3) = 1` (the flipped terms are `e123`, `e145`, `e257`, and `e347`).
- `spread_of_g2_conj` needed transitivity of `G₂`, which is not proved, and `rotations_classified` was only `rfl`: both are dropped; the witness is `rotations_transitiveRotations` plus `rotations_first_case`, and `G₂` transitivity on `S^6` stays cited (Bryant §2.3).
- `aboutPole_mulVec_pole` was placed in `Turns`: the plan now names `ThreeDimensions.aboutPole_mulVec_pole`.
- The interface was called strictly the weakest, and the fixed-vector case was said to have no short proof: it is now a weak sufficient form implied by `TurnsFromTransitivity`, the uses need dimension different from `n` and from `n + 1`, and the hard obstruction named is the 2-plane field (Milnor 1978 is not used; its citation was not checked).
- The M2 estimate of 8 h was too small for the trilinear identity and the sign frame: the frame is now `U ↦ conj U` with a rename and no sign flips, and the budget is 10 to 14 h.
- Milestones were written as edits to `lean/FromAxioms/`, `Turns.lean`, `QubitFromPairs.lean`, `map/sources.js`, and `TODO.md`: they now live in `lean/drafts/sphere-groups/` until a later install, and §7 only lists those edits as later steps (the plan file is already `lean/drafts/plans/turns.md`; after the `Turns.lean` docstring rewrite, `fultonharris1991` comes out of `map/sources.js`).
- A proof of the classification was not safe to schedule: `EvenSphereClassification` stays a cited `Prop`, M3 only discharges `TurnsFromTransitivity` from it, and there is no new axiom.
