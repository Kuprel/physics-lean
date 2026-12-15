# Plan `turns`: scope of the cited box `given-turns`

Read only. Nothing under /Users/kuprel/quantum was edited and nothing was compiled.

## 1. What the library uses, and the answer to the scope question

**Who takes `hTT`.** `Turns.TurnsFromTransitivity` enters as `hTT` in exactly these theorems:
`Turns.link_needs_three_of_transitive`, `Turns.link_needs_three_of_local`,
`Turns.bit_has_three_dimensions_of_transitive`, `Turns.qubit_bit_has_three_dimensions_of_transitive`,
`Turns.bit_has_three_dimensions` (Turns.lean), and `QubitFromPairs.bit_is_the_bloch_ball_of_pairs` and
`QubitFromPairs.bloch_ball_of_pairs_example`. `Counting.lean` names it only in its docstring. On the map the only
arrow out of `given-turns` is `given-turns>link-needs-three` (kind `cited`), and the 64 dependants all come
through `link-needs-three`.

**What the proof does with it.** `link_needs_three_of_transitive` uses `hTT` once. It gets a set of turns about the
pole and feeds it to the table algebra:

* case 1 (`aboutPole R ∈ 𝒢` for all `R ∈ SO(n)`): `ThreeDimensions.interacting_bits_force_three_dimensions`,
  and through it `invariant_subspace_is_everything`. That lemma uses only the half turns `halfTurn` and one
  rotation with no zero entry (`exists_rotation_no_zero_entry`).
* case 2 (`n = 6`, `realify SU(3)` in a frame): restricted to real `U ∈ SO(3)` it gives the block turns
  `1 ⊗ U`, and `blocks_bound` / `block_heart` give `9 ≤ n + 1 = 7`, a contradiction.

Both cases do one thing. The tables `Turns.tables 𝒮` form a subspace of `n × n` matrices. It is closed under
`M ↦ R M Sᵀ` for turns `R`, `S` about the pole in the group, and `Turns.tables_bounds` puts its dimension in
`[n, n + 1]`. The turns force any nonzero such subspace to have more than `n + 1` dimensions.

**Answer.**

1. *The full classification is not needed.* The counting of Step 3 (`Counting.bit_dimension`) gives
   `d = n + 1 = 2^r − 1`, which is odd, and `TurnsFromTransitivity` is already stated only for odd `d`. On an
   even-dimensional sphere `S^n` (`n` even) the only compact connected groups acting transitively are `SO(n+1)`
   and, for `n = 6`, `G₂` (Masanes, Müller, Pérez-García, Augusiak 2014, Table I, rows with odd `d`).
   `Spin(7)` (on `S^7`, `d = 8`), `Spin(9)` (`d = 16`) and the `U`, `SU`, `Sp` families all have even `d` and never
   arise. The TODO line asking about `Spin(7)` can be closed: it is not needed.
2. *The weakest statement the uses need* is the following. For even `n ≥ 4` (and for the main theorem only
   `n = 2^r − 2` with `r ≥ 3`, so `n ∈ {6, 14, 30, …}`), take a closed connected group of rotations of `ℝ^(n+1)`
   that is transitive on the unit sphere. Every nonzero subspace of `n × n` tables that is closed under
   `M ↦ R M Sᵀ` for its turns `R`, `S` about the pole has more than `n + 1` dimensions. Below this is
   `PoleTurnsSpreadAt n`. It is strictly weaker than `TurnsFromTransitivity`: it says nothing about which group
   occurs, only that its pole stabilizer spreads tables.
3. *No short proof of that weaker statement is known, and I see no short new one.* Even at `n = 6` it carries
   the `G₂` phenomenon. Any proof has to use the topology of even spheres (Euler characteristic 2), because
   the algebra alone fails as soon as the stabilizer `H` has a small invariant subspace on the tangent space:
   * A fixed tangent vector (1-dim summand `X`) gives the `H×H`-invariant tables `Hom(V, X)` of dimension
     exactly `n`. To exclude it you need the hairy ball theorem (`H`-fixed `w` gives the continuous nowhere-zero
     field `gp ↦ g w`).
   * A 2-dim summand `X ≅ ℂ` with complement `W` of complex type already allows an invariant table space of
     dimension `2 + (n − 2) = n`: one 2-dim half of `X ⊗ X` plus one `(n−2)`-dim half of `X ⊗ W`. To exclude
     it you need "no continuous field of tangent 2-planes on `S^n`, `n` even". That is Steenrod's theorem,
     proved with Euler classes (Steenrod 1951), or, on the Lie side, equal rank (Hopf-Samelson 1940) plus
     Weyl-group arguments.

   Mathlib has none of this: no hairy ball, no Euler class, no maximal tori of compact groups, and no theorem
   that closed matrix groups are Lie groups. A sufficient condition that would make the algebra short is
   *isotropy irreducibility*: `H` acts irreducibly on `ℝ^n`, and then a Burnside and Frobenius bound gives
   `dim ≥ n²/4 > n + 1` for `n ≥ 6`. But on even spheres isotropy irreducibility is itself no easier than the
   classification.
4. *Honest estimate for proving the classification on even spheres in Lean.* It needs Cartan's closed-subgroup
   theorem, maximal tori and Weyl groups of compact connected Lie groups, Hopf-Samelson (via Lefschetz or
   rational cohomology of `G/H`), then Borel's argument or the Borel-de Siebenthal list of maximal-rank
   subgroups, and the identification of `G₂`. That is well over 1000 hours of foundational Mathlib work. It
   cannot be planned as few-hour milestones. **Recommendation: keep the classification cited.**

**What can be done now, in about 20 hours.**

* (a) Make every theorem take only the weakest statement it uses (`PoleTurnsSpreadAt n`, required only when
  `4 ≤ n`).
* (b) Shrink the cited text to a literal published statement: the classification of transitive groups on
  even spheres, with `G₂` defined as Bryant's stabilizer of `φ`.
* (c) Prove the parts that are now inside the citation but are provable: `G₂ ⊇ SU(3)` about a pole (the
  current box cites "Fulton and Harris, Exercise 22.27", which I could not verify), the passage to "turns about
  the pole", and both cases of the spread statement.

After this the chain is `classification (cited) ⇒ TurnsFromTransitivity (proved) ⇒ PoleTurnsSpreadAt n (proved)
⇒ link_needs_three`. The qubit witness (`n = 2`) needs no cited input at all, because the spread hypothesis is
only demanded for `4 ≤ n`.

**How this differs from the literature.** Masanes and Müller 2011 Sec. IV E, and Masanes et al. 2014 Sec. IV
(cases F "G2" and the `SO(d)` case), use the classification to get the whole group, then run a Lie-algebra
computation group by group. Here the group enters only through one statement about tables (`PoleTurnsSpreadAt`),
and both groups are handled by one lemma (`block_heart`, with `m = n` or `m = 3`). The `G₂ ⊇ SU(3)` step,
which they cite, is proved.

## 2. Published sources (all checked)

| key | reference | checked | used for |
|---|---|---|---|
| `montgomery1943` (exists) | D. Montgomery, H. Samelson, "Transformation groups of spheres", Ann. of Math. 44(3), 454-470 (1943), doi:10.2307/1968975 | Crossref: title, authors, vol. 44, p. 454, 1943 | the classification (cited) |
| `borel1949` (exists) | A. Borel, "Some remarks about Lie groups transitive on spheres and tori", Bull. AMS 55(6), 580-587 (1949), doi:10.1090/S0002-9904-1949-09251-0 | Crossref: all fields | the classification (cited) |
| `masanes2014` (exists) | L. Masanes, M. P. Müller, D. Pérez-García, R. Augusiak, "Entanglement and the three-dimensionality of the Bloch ball", J. Math. Phys. 55, 122203 (2014), arXiv:1111.4060 | arXiv page: title, all four authors, journal ref | Sec. IV A and Table I: the list of groups, and the passage from an abstract action to "up to an orthonormal change of coordinates" by polar decomposition. Sec. IV F: the stabilizer of `e₁` in `G₂` is `SU(3)` |
| `masanes2011` (exists) | L. Masanes, M. P. Müller, "A derivation of quantum theory from physical requirements", New J. Phys. 13, 063001 (2011), arXiv:1004.1483 | arXiv page | Sec. IV E (the current form of `hTT`) |
| `bryant2006` (**new**) | R. L. Bryant, "Some remarks on G₂-structures", Proc. Gökova Geometry-Topology Conf. 2005, International Press (2006), 75-109, arXiv:math/0305124 | arXiv page and PDF text: eq. (2.1), Definition 1, §2.2, §2.3 | `φ = e123 + e145 + e167 + e246 − e257 − e347 − e356`. `G₂ = {g ∈ GL(7) : g*φ = φ}` (compact, connected, simple, by Schouten's theorem). `G₂` preserves the metric. §2.3: transitive on `S^6` with stabilizer `SU(3)` |
| `hopfsamelson1940` (new, context only) | H. Hopf, H. Samelson, "Ein Satz über die Wirkungsräume geschlossener Liescher Gruppen", Comment. Math. Helv. 13, 240-251 (1940), doi:10.1007/BF01378063 | Crossref | only in the "why no short proof" note |
| `steenrod1951` (new, context only) | N. Steenrod, *The Topology of Fibre Bundles*, Princeton Univ. Press (1951), doi:10.1515/9781400883875 | Crossref: title, author, publisher, year. The section number of the plane-field theorem was **not** checked, so cite the book without a section | only in the "why no short proof" note |

Drop `fultonharris1991#Exercise 22.27` from `given-turns`. The exercise number was not verified, and the fact
it is cited for (`SU(3)` inside `G₂` about a pole) becomes a theorem here, sourced to Bryant §2.3 and Masanes
et al. 2014 Sec. IV F.

Checked by me: in Bryant's φ, with `e1` as the pole and `z_k = x_{2k} + i x_{2k+1}` (k = 1, 2, 3),
`φ = e1 ∧ (e23 + e45 + e67) + Re(dz1∧dz2∧dz3)`. The real part expands to `e246 − e257 − e347 − e356`. So
`φ = dt∧ω + Re Ω`, and `diag(1, U)` keeps it for `U ∈ SU(3)`: `U` keeps the Hermitian form, so `ω` is kept,
and `det U = 1` keeps `Ω`.

## 3. Named hypotheses after the change

* `Turns.PoleTurnsSpreadAt n` (**weakest, what theorems take**). Sources: it follows from the classification
  (montgomery1943, borel1949, masanes2014 Sec. IV A / Table I) by M1 and M3. It is used only for `4 ≤ n`.
* `SphereGroups.EvenSphereClassification` (**the only cited mathematics**). It is the literal published
  statement, restricted to odd `d`: `𝒢 = SO(n+1)`, or `n = 6` and `𝒢 = O G₂ Oᵀ` for an orthogonal `O`, with
  `G₂` Bryant's group.
* `Turns.TurnsFromTransitivity` stays as a `def`, but it is now **proved** from `EvenSphereClassification`
  (M3). It is no longer a hypothesis of any physics theorem.

No new physics hypotheses.

*Rejected alternative.* A Hurwitz-Radon route (Radon 1922, Abh. Math. Sem. Hamburg 1, 1-14,
doi:10.1007/BF02940576, checked) would avoid all group theory. Suppose the equator states of the shared bit have
orthogonal tables. Then 3 dimensions of such tables give two anticommuting complex structures, so `ℍ` acts and
`4 ∣ n`. That contradicts `n = 2^r − 2 ≡ 2 (mod 4)`. But it needs a new physics hypothesis (perfect correlation
in every direction for the equator of the shared bit), which A1-A5 do not give. It is against "keep the
axioms minimal", so it is not planned.

## 4. Milestones

### M1 `lean/FromAxioms/TurnsSpread.lean` (about 5 h): the weakest interface

Imports `FromAxioms.Turns`. It reuses `ThreeDimensions.invariant_subspace_is_everything`,
`ThreeDimensions.aboutPole`, `Turns.tables_mul_mem`, `Turns.tables_bounds`, `Turns.Nonneg`, `Turns.BitGroup.core`,
`Turns.block_heart`, `Turns.inFrame`, `Turns.inFrame_injective`, `Turns.inFrame_framedTurn_mul`,
`Turns.blockTurn_one`, `Turns.blockTurn_transpose`, `Turns.framedTurn`, `Turns.turn_eq_localPair`,
`Turns.aboutPole_mulVec_pole`, `Turns.two_le_of_bitGroup`, `ThreeDimensions.three_of_counting`,
`Counting.bit_dimension`, `TwoBits.weight_nonneg_of_products`, `TwoBits.sharedBit_dimension`, and from Mathlib
`Submodule.equivMapOfInjective`, `Module.finrank_matrix`.

```lean
namespace FromAxioms.Turns
/-- The turns about the pole that `𝒢` holds. -/
def poleTurns (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {R | aboutPole R ∈ 𝒢}

/-- A set of tables closed under `M ↦ R M Sᵀ` for turns `R`, `S` in `𝒦`. -/
def TwoSided (𝒦 : Set (Matrix (Fin n) (Fin n) ℝ))
    (𝒯 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∀ R ∈ 𝒦, ∀ S ∈ 𝒦, ∀ M ∈ 𝒯, R * M * Sᵀ ∈ 𝒯

/-- **The weakest input** (named hypothesis; true by the cited classification, M3):
the turns about the pole of a closed connected group transitive on the sphere spread every
nonzero two-sided set of tables over more than `n + 1` dimensions. -/
def PoleTurnsSpreadAt (n : ℕ) : Prop :=
  ∀ 𝒢 : Set (Matrix (Coord n) (Coord n) ℝ), TransitiveRotations 𝒢 →
    ∀ 𝒯 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ), TwoSided (poleTurns 𝒢) 𝒯 → 𝒯 ≠ ⊥ →
      n + 1 < Module.finrank ℝ 𝒯

-- pure algebra, cut out of `blocks_bound`
theorem framed_tables_bound (hm : 3 ≤ m) (e : Fin n ≃ ι × Fin m) {P} (hPP : Pᵀ * P = 1)
    (𝒯 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (h : ∀ U ∈ SO(m), ∀ V ∈ SO(m), ∀ M ∈ 𝒯,
      framedTurn e P U * M * (framedTurn e P V)ᵀ ∈ 𝒯) (hne : 𝒯 ≠ ⊥) :
    m * m ≤ Module.finrank ℝ 𝒯
-- case 1 of the classification
theorem spread_of_rotations (hn : 3 ≤ n) {𝒯} (h : TwoSided (SO(n) : Set _) 𝒯) (hne : 𝒯 ≠ ⊥) :
    n + 1 < Module.finrank ℝ 𝒯          -- via invariant_subspace_is_everything; n*n > n+1
theorem spreadAt_of_turnsFromTransitivity (hTT : TurnsFromTransitivity) (hn : Even n)
    (h4 : 4 ≤ n) : PoleTurnsSpreadAt n   -- case 1: spread_of_rotations; case 2: framed_tables_bound m = 3, 9 > 7
-- the physics theorems, now with the weakest input
theorem link_needs_three_of_spread (hS : 4 ≤ n → PoleTurnsSpreadAt n) (𝒮) (𝒢) (hG : BitGroup 𝒢)
    (hloc : …same as now…) (hP : Nonneg 𝒮) (hA3 : finrank (vectorSpan ℝ (sharedBit 𝒮)) = n + 1)
    (hn : Even n) : n + 1 ≤ 3
theorem bit_has_three_dimensions_of_spread (hS : 4 ≤ n → PoleTurnsSpreadAt n) … : n + 1 = 3
theorem bit_has_three_dimensions' (hS : 4 ≤ n → PoleTurnsSpreadAt n) … : n + 1 = 3  -- TwoBits form
-- witness: the qubit needs no cited input
theorem qubit_bit_has_three_dimensions : 2 + 1 = 3 :=
  bit_has_three_dimensions_of_spread (by omega) qubitShared rotationsThree rotations_bitGroup …
```

Proof of `link_needs_three_of_spread`. Let `C = closure (pathComponentIn 𝒢 1)`, from `BitGroup.core`. For
`R`, `S` in `poleTurns C`, `hloc` gives the hypothesis `hL` of `tables_mul_mem` with `𝒦 = poleTurns C`. So
`TwoSided (poleTurns C) (tables 𝒮)`. `tables_bounds` gives `n ≤ dim ≤ n + 1`, and `tables 𝒮 ≠ ⊥` because
`n ≥ 1`. If `4 ≤ n`, then `hS` contradicts the upper bound. Otherwise `n` is even and `n ≤ 2`, so
`n + 1 ≤ 3`. Keep the old names (`link_needs_three_of_transitive`, …, `bit_has_three_dimensions`) as one-line
corollaries that take `hTT` and go through `spreadAt_of_turnsFromTransitivity`, so `QubitFromPairs` and the
map keep working. Then switch `QubitFromPairs.bit_is_the_bloch_ball_of_pairs` to `hS`.

### M2 `lean/FromAxioms/G2Form.lean` (about 8 h): Bryant's `G₂` and its turns about a pole

Imports `FromAxioms.Turns`. It reuses `Turns.realify`, `Turns.aboutPole_mem_rotations`, `Turns.mem_rotations_iff'`,
`Turns.transpose_mem_rotations'`, `Turns.isClosed_rotations`, and the `hreal` block inside
`link_needs_three_of_transitive`, which becomes a lemma `realify_ofReal`. From Mathlib it uses
`Matrix.det_fin_three`, `Matrix.det_mul`, `Matrix.mem_specialUnitaryGroup_iff`, `Matrix.mem_unitaryGroup_iff`,
`continuous_matrix`, `isClosed_iInter`, `isClosed_eq`.

```lean
namespace FromAxioms.G2Form
/-- Bryant's coordinates on `Coord 6`: pole = e₁, `Sum.inr k` = e_{k+2}. -/
def bryantPhi (x y z : Coord 6 → ℝ) : ℝ := -- e123+e145+e167+e246−e257−e347−e356, as a sum of 3×3 dets
/-- `G₂` (Bryant 2006, eq. (2.1), Definition 1), inside the rotations. -/
def g2 : Set (Matrix (Coord 6) (Coord 6) ℝ) :=
  {g | g ∈ Matrix.specialOrthogonalGroup (Coord 6) ℝ ∧
       ∀ x y z, bryantPhi (g *ᵥ x) (g *ᵥ y) (g *ᵥ z) = bryantPhi x y z}
theorem g2_one_mem; theorem g2_mul_mem; theorem g2_transpose_mem; theorem isClosed_g2
/-- `φ = dt∧ω + Re Ω` in complex coordinates `z_k = x_{2k} + i x_{2k+1}` (polynomial identity, `ring`). -/
theorem bryantPhi_eq_kahler (x y z) : bryantPhi x y z = t x * ω (z y) (z z) + … + (det ![zx, zy, zz]).re
/-- The fixed frame that turns `realify` (opposite complex structure) into Bryant's coordinates:
`(0,k) ↦ e_{2k+2}` with sign `+`, `(1,k) ↦ e_{2k+3}` with sign `−`. -/
def bryantFrame : Matrix (Fin 6) (Fin 6) ℝ ;  def bryantIdx : Fin 6 ≃ Fin 2 × Fin 3
theorem bryantFrame_orth : bryantFrameᵀ * bryantFrame = 1
/-- **SU(3) turns about the pole lie in G₂** (Bryant 2006 §2.3; Masanes et al. 2014 Sec. IV F). -/
theorem aboutPole_realify_mem_g2 {U} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    aboutPole (bryantFrame * (realify U).submatrix bryantIdx bryantIdx * bryantFrameᵀ) ∈ g2
-- witness that the second case is real: G₂ is not all of SO(7)
theorem g2_ne_rotations : g2 ≠ (Matrix.specialOrthogonalGroup (Coord 6) ℝ : Set _)
  -- the half turn in the (e2,e4) plane is a rotation and flips the sign of e246
```

### M3 `lean/FromAxioms/SphereGroups.lean` (about 6 h): the cited classification, and `TurnsFromTransitivity` proved

Imports `G2Form` and `TurnsSpread`. It reuses `Turns.eq_aboutPole_of_mulVec_pole` (copy it without the
determinant to get `eq_aboutPole_of_orthogonal`), `Turns.aboutPole_mulVec_pole`, `Turns.orthogonal_dotProduct`,
`ThreeDimensions.pole_dotProduct_pole`, `Turns.rotations_transitiveRotations`, and `aboutPole_mul_blocks`
(or prove `aboutPole_mul : aboutPole R * aboutPole S = aboutPole (R * S)` with `Matrix.fromBlocks_multiply`).

```lean
/-- **Cited, not proved.** Montgomery-Samelson 1943, Borel 1949, in the linear form of
Masanes et al. 2014, Sec. IV A and Table I, rows with odd `d = n + 1`. -/
def EvenSphereClassification : Prop :=
  ∀ (n : ℕ) (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)), Even n → TransitiveRotations 𝒢 →
    𝒢 = Matrix.specialOrthogonalGroup (Coord n) ℝ ∨
    ∃ h6 : n = 6, ∃ O : Matrix (Coord 6) (Coord 6) ℝ, Oᵀ * O = 1 ∧
      h6 ▸ 𝒢 = (fun g => O * g * Oᵀ) '' G2Form.g2
theorem eq_aboutPole_of_orthogonal {B} (hB : Bᵀ * B = 1) (hp : B *ᵥ pole n = pole n) :
    ∃ P, Pᵀ * P = 1 ∧ B = aboutPole P
theorem turnsFromTransitivity_of_classification (h : EvenSphereClassification) :
    TurnsFromTransitivity
theorem spreadAt_of_classification (h : EvenSphereClassification) (hn : Even n) (h4 : 4 ≤ n) :
    PoleTurnsSpreadAt n
-- witnesses: the hypothesis' first case holds for the rotations; the second case's group exists
theorem rotations_classified : rotationsThree = Matrix.specialOrthogonalGroup (Coord 2) ℝ  -- rfl, n = 2
theorem spread_of_g2_conj (O) (hO : Oᵀ * O = 1) (𝒯) (hT : TwoSided (poleTurns ((fun g => O*g*Oᵀ) '' g2)) 𝒯)
    (hne : 𝒯 ≠ ⊥) : 7 < Module.finrank ℝ 𝒯   -- uses the given transitivity only through the
                                              -- TransitiveRotations hypothesis, as below
```

Case 2 of `turnsFromTransitivity_of_classification`. The vector `O *ᵥ pole` is a unit vector. Transitivity of
`𝒢` gives `A = O g Oᵀ ∈ 𝒢` (with `g ∈ g2`) and `A *ᵥ (O *ᵥ pole) = pole`. So `B := O * g` is orthogonal and
fixes the pole, and `eq_aboutPole_of_orthogonal` gives `B = aboutPole P'`. For `U ∈ SU(3)`, take
`k = aboutPole (bryantFrame * realify U … * bryantFrameᵀ) ∈ g2` (M2). Then
`O (g k gᵀ) Oᵀ = B k Bᵀ = aboutPole (P' * bryantFrame * realify U … * (P' * bryantFrame)ᵀ)`, and it lies in `𝒢`.
The frame is `P := P' * bryantFrame`, `e := bryantIdx`. Transitivity of `G₂` itself is **not** needed. The
stated `spread_of_g2_conj` should take the `TransitiveRotations` hypothesis of the conjugate group, or be dropped
in favour of `spreadAt_of_classification`.

## 5. Witnesses

* `PoleTurnsSpreadAt`: both groups the classification allows satisfy its conclusion, by proof
  (`spread_of_rotations`, and case 2 of `spreadAt_of_turnsFromTransitivity` with `aboutPole_realify_mem_g2`).
* All the physics hypotheses hold together at `n = 2`: `qubit_bit_has_three_dimensions` uses no cited input,
  since `4 ≤ 2` is false.
* `EvenSphereClassification`: `rotations_first_case` (exists) shows a group meeting `TransitiveRotations` in its
  first case. `g2_ne_rotations` shows the second case is a different group.

## 6. Risks

* **Coordinates.** `realify` uses the opposite complex structure (`z = a − i b`). `bryantFrame` must flip the
  `b` signs. If a sign is wrong, `aboutPole_realify_mem_g2` fails. Check it first on `U = diag(e^{iθ}, e^{−iθ}, 1)`.
* **Matching the citation.** `g2` is defined inside `SO(7)`. Bryant's Definition 1 is inside `GL(7)`, and §2.2
  says the group keeps the metric and the orientation, so the sets agree. Say this in the docstring.
  Masanes et al. allow any orthonormal change of frame, so `O` need only be orthogonal (det ±1).
* **Dependent `n = 6`.** The `h6 ▸` in `EvenSphereClassification` is awkward. Alternative: state the second case
  as `∃ e : Coord n ≃ Coord 6, …` or quantify over `n = 6` by `subst` before stating it. Choose whichever the
  existing `hn6 : n = 6 := by simpa using Fintype.card_congr e` pattern handles.
* **`bryantPhi_eq_kahler`.** A trilinear identity in 21 variables. `ring` should manage after `det_fin_three`,
  but it may be slow. Split it into the `ω` part and the `Ω` part.
* **Nothing here removes the citation.** The cited content shrinks to a verbatim published theorem, and every
  theorem's input becomes the weakest one. Section 1 explains why a full proof is not plannable now.
* The compile queue is full, so none of this was compiled. All signatures above are sketches.

## 7. Map and TODO changes when done

**Map** (`map/data-1.js`):

* `given-turns`:
  * `t`: "Which closed groups can move every point of an even-dimensional sphere to every other".
  * `src`: `["montgomery1943", "borel1949", "masanes2014#Section IV A and Table I", "masanes2011#Section IV E"]`.
    Drop `fultonharris1991#Exercise 22.27`.
  * `math`: `G\subseteq SO(d)` closed, connected, transitive on the sphere, `d` odd `⇒ G=SO(d)`, or `d=7` and
    `G=O\,G_2\,O^{T}`.
  * `x`: say that only odd `d` is needed, so `Spin(7)`, `Spin(9)`, `U`, `SU` and `Sp` never arise. The turns of
    `G₂` about a pole and the passage to turns are proved. Only the list of groups is cited.
  * `lean`: `['SphereGroups:EvenSphereClassification', 'SphereGroups:turnsFromTransitivity_of_classification',
    'SphereGroups:spreadAt_of_classification', 'G2Form:g2', 'G2Form:aboutPole_realify_mem_g2',
    'G2Form:g2_ne_rotations', 'Turns:TurnsFromTransitivity', 'Turns:TransitiveRotations', 'Turns:realify',
    'Turns:rotations_transitiveRotations', 'Turns:rotations_first_case']`.
* `link-needs-three`:
  * add `'TurnsSpread:link_needs_three_of_spread', 'TurnsSpread:PoleTurnsSpreadAt',
    'TurnsSpread:spread_of_rotations', 'TurnsSpread:framed_tables_bound',
    'TurnsSpread:spreadAt_of_turnsFromTransitivity', 'TurnsSpread:qubit_bit_has_three_dimensions'` to `lean`.
  * In `g`, replace "With A4 and the cited classification … this gives the turns about the pole" with: the
    proof needs only that the turns about the pole spread tables (`PoleTurnsSpreadAt`, for `d ≥ 5`), which the
    cited classification gives.
* `map/formal.js`: keep `given-turns>link-needs-three` as `cited`, and point its theorem to
  `TurnsSpread.link_needs_three_of_spread` via `SphereGroups.spreadAt_of_classification`.
* `map/sources.js`: add `bryant2006`, and add `hopfsamelson1940` and `steenrod1951` only if the note in §1.3
  goes on the page.
* `tools/mksources.py`: register `TurnsSpread`, `G2Form`, `SphereGroups`. `FromAxioms.lean`: import the three.

**TODO.md**:

* In "Plans to write next", mark the `given-turns` scope done and point to this plan.
* Replace the "Published · `given-turns`" item with:
  - [ ] **`given-turns` narrowed.** M1 `TurnsSpread` (theorems take `PoleTurnsSpreadAt n` for `4 ≤ n`; qubit
    witness without cited input), M2 `G2Form` (Bryant's `G₂`, `SU(3)` turns about a pole proved), M3
    `SphereGroups` (cited `EvenSphereClassification`, the literal statement for odd `d` ⇒
    `TurnsFromTransitivity` proved). `Spin(7)` and the odd-sphere groups are not needed (d = 2^r − 1 is odd).
    The classification itself stays cited: proving it needs maximal tori, Hopf-Samelson and Borel, or Euler
    classes, none of them in Mathlib (estimate > 1000 h).
* Update the docstrings that cite Fulton-Harris in `Turns.lean` (lines 440-442 of the `TurnsFromTransitivity`
  docstring) to Bryant §2.3 and Masanes et al. 2014 Sec. IV F, and to the new proof.

## Skeptic's findings, to fix before proving

A second reader checked this plan against the sources and the library and did not pass it.
Fix each point in the plan before starting its milestones.

- The named hypothesis is false for odd n, and the interface as sketched cannot be discharged in the main theorem. PoleTurnsSpreadAt n has no parity guard, and it fails for odd n >= 3. Example, n = 5 (d = 6): U(3) is closed, connected and transitive on S^5. Its pole stabilizer U(2) fixes the tangent direction i*pole, so the tables w v^T give a two-sided space of dimension 5 <= n+1. The same happens with U(4) at n = 7. The plan gives bit_has_three_dimensions_of_spread and the switched QubitFromPairs.bit_is_the_bloch_ball_of_pairs (generic n, no Even n hypothesis) the input hS : 4 <= n -> PoleTurnsSpreadAt n. But spreadAt_of_classification needs (hn : Even n), so for generic n hS is not dischargeable from the cited classification. Its docstring ('true by the cited classification') is also wrong as stated. Fix: guard it, i.e. hS : Even n -> 4 <= n -> PoleTurnsSpreadAt n, or put `Even n ->` inside the def. Prove spreadAt_of_classification in that form. Inside bit_has_three_dimensions_of_spread, supply evenness from Counting.bit_dimension, as heven is supplied now.
- Wrong section of Masanes et al. 2014 (arXiv:1111.4060, text checked). Sec. IV F is 'SO(d) for d >= 4'. G2 is Sec. IV I: 'H1 ≅ H_SU(3), which is transitive on the 6-sphere'. The G2 description and the linear uniqueness are in Appendix F. Fix every 'masanes2014#Section IV F' (Sec. 2 table, M2 'cited', the aboutPole_realify_mem_g2 docstring) to 'Section IV I and Appendix F'. Fix the 'How this differs' sentence ('cases F "G2" and the SO(d) case') to 'Sec. IV F (SO(d)) and Sec. IV I (G2)'.
- EvenSphereClassification is called 'the literal published statement', but the sources that were checked do not support that. (a) Masanes et al. 2014 Sec. IV A gives the abstract classification only 'up to topological equivalence'. The linear form needs their per-group uniqueness 'up to linear equivalence', which is in the appendices (Appendix A for linear actions, Appendix F.2 for G2), plus the polar-form step. Add Appendices A and F.2 to the citation. (b) The nearly verbatim source is Masanes and Mueller 2011 Sec. IV E: 'For odd d2, the only possibility is C2 = SO(d2), except for d2 = 7 where there are additional possibilities: C2 = M G2 M^T ⊂ SO(7) for any M ∈ O(7)'. Cite that as the statement, not only as 'the current form of hTT'. (c) Their G2 is 'the fundamental representation' (Fulton-Harris; Masanes 2014 uses Arenas' matrix parametrization), not Bryant's phi-stabilizer. That the phi-stabilizer is G2 in its fundamental representation is one more cited step: Bryant (2.1)-(2.2), Schouten's theorem, Sec. 2.7.1, together with the uniqueness of the 7-dim irreducible representation (Masanes 2014 App. F.2). The docstring must say so.
- The contents of Montgomery-Samelson 1943 and Borel 1949 were not checked, only Crossref metadata; I checked that too. Secondary sources say Montgomery-Samelson settled even spheres only up to finitely many dimensions, and that later work (Wang 1949, Borel) closed the gap and placed G2 on S^6. So the even-sphere statement may not be contained in these two papers alone. Fix: cite them 'as cited by Masanes et al. 2014 refs 30-31 and Masanes-Mueller 2011 Sec. IV E', and record that their text was not read. Do not attribute specific theorems to them. Add a further source (for example Borel 1950, or a modern survey with a proof) only after its DOI and content are checked.
- The witness g2_ne_rotations is justified wrongly. The half turn in the (e2,e4) plane sends e2 -> -e2 and e4 -> -e4, so e246 is unchanged, not flipped. It does flip e123, e145, e257 and e347, so the witness itself still works. Fix the text: phi(g e1, g e2, g e3) = phi(e1, -e2, e3) = -1, while phi(e1, e2, e3) = 1.
- M3 sketches two declarations that should go. (a) spread_of_g2_conj is ill-posed: without transitivity of the conjugate group, or a proof that G2 is transitive (not planned), the pole turns of O g2 O^T are not controlled. The plan admits this. Fix: drop it and keep spreadAt_of_classification. (b) rotations_classified is a trivial rfl and witnesses nothing. Fix: drop it, or say that the witness for EvenSphereClassification is rotations_transitiveRotations (hypotheses satisfiable) with the first case holding. Say plainly that nothing in Lean shows the second (G2) case occurs, because G2's transitivity on S^6 stays cited (Bryant Sec. 2.3).
- Wrong namespace: aboutPole_mulVec_pole is ThreeDimensions.aboutPole_mulVec_pole (ThreeDimensions.lean:491), not Turns.aboutPole_mulVec_pole. Every other declaration named in M1-M3 exists with the stated meaning: invariant_subspace_is_everything, aboutPole_mul_blocks, eq_aboutPole_of_mulVec_pole, tables_bounds, block_heart, inFrame_*, framedTurn, blockTurn_*, realify, mem_rotations_iff', isClosed_rotations, orthogonal_dotProduct, pole_dotProduct_pole, two_le_of_bitGroup, Counting.bit_dimension, TwoBits.weight_nonneg_of_products and sharedBit_dimension.
- Overstated wording. (a) PoleTurnsSpreadAt is 'strictly weaker' than TurnsFromTransitivity only in the sense that it follows from it and names no group. Say 'implied by' instead. (b) It is not literally the weakest input. The uses only need that no two-sided table space has dimension n or n+1 (tables_bounds). Either state it that way, which matches the hairy-ball and 2-plane obstructions the plan discusses, or call it 'a weak sufficient form'. (c) In the 'no short proof' note, the fixed-vector case does have a short analytic proof (Milnor's hairy-ball proof, 1978; verify the citation before using it). The real obstruction is the 2-plane-field case. The conclusion stands.
- M2 estimate of 8 h looks optimistic. It covers the trilinear 21-variable identity, the realify/conjugate sign convention, unitarity giving omega invariance and det U = 1 giving Omega invariance through a complex-real dictionary, and the closed-group lemmas. Budget 10-14 h, or simplify: realify(SU(3)) is closed under U -> conj U, so map U to conj U instead of building a sign-flipped bryantFrame.
- Map/TODO housekeeping. Once the docstring in Turns.lean (lines 440-442) is rewritten, fultonharris1991 has no users left, so remove its entry from map/sources.js (line 197). TODO.md says plans go in lean/drafts/plans/, so copy the plan to lean/drafts/plans/turns.md before pointing the TODO at it. In the new given-turns 'x' text, attribute the linear form to Masanes-Mueller 2011 Sec. IV E and Masanes et al. 2014 Sec. IV A and Appendices A and F.
