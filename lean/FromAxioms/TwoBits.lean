import FromAxioms.StateCount
import FromAxioms.Capacity

/-!
# Two bits: product measurements and the subspace conditions for the pair

`ThreeDimensions.interacting_bits_force_three_dimensions` makes three assumptions about a set
`𝒮` of states of a pair of ball-shaped bits. This file restates two of them in the words of
the axioms. The third stays a separate assumption.

* **Product measurements.** `IsMeasurement` names the straight-line rules whose values on the
  unit ball lie between 0 and 1, and exact bit tests says that each of them is a measurement on one bit.
  Each bit can be measured on its own, so a state of the pair gives odds that a rule `e` on the
  first bit and a rule `f` on the second both say yes. Odds follow mixtures of measurements, so
  this table is bilinear in `e` and `f`. By local tomography the table fixes the state. `odds_tripleOf` and
  `tripleOf_odds` together show that every bilinear table that gives the two sure rules odds
  one is `odds ω` for exactly one triple `ω`: the two states and the table of correlations.
  `odds_yes` shows that `weight ω a b` is four times the odds of "yes along `a`" on the first
  bit and "yes along `b`" on the second. So nonnegative odds for every pair of measurements is
  the same as the first assumption, a `weight` that is never negative on unit vectors
  (`products_iff_weight_nonneg`).
* **the subspace conditions for the pair.** By the subspace conditions the states that never read `01` or `10` form a bit. `SharedIsBit`
  says this in ball coordinates, and `sharedBit_dimension` turns it into the third assumption,
  the dimension count `n + 1`.
* **Turns about the poles.** The hypothesis `hL` allows every rotation about
  each pole independently. pure-state reachability alone allows the seven-dimensional group G₂,
  whose pole group is SU(3) (`Exceptional.stabilizer_at_pole`).
  `SphereRecovery.shared_bit_bound` proves the bound for odd dimensions
  using pure-state reachability and locality, including that exceptional possibility.

`qubitPairs_satisfies_link_hypotheses` checks that the set of all states of two qubits meets
the three hypotheses of `link_needs_three`. Its turns are conjugations by the unitary matrices
`Qubit.U θ ⊗ Qubit.U φ` (`turn_blochPair`), and among its states those that never read `01` or
`10` are exactly the shared bit `ThreeDimensions.qubitShared` (`sharedBit_qubitPairs`).
`qubitShared_satisfies_link_hypotheses` checks the same for the shared bit alone.
`qubit_satisfies_pairs_hypotheses` adds a continuous flip of the pole and the complex count, so
all the hypotheses of `bit_has_three_dimensions_of_pairs` can hold together.
-/

namespace FromAxioms.TwoBits

open Matrix ThreeDimensions

noncomputable section

variable {n : ℕ}

/-! ## Measurements on one bit -/

/-- A straight-line rule on the ball of one bit. The pair `(α, a)` gives the state `x` the
number `α + a ⬝ᵥ x`. -/
abbrev Rule (n : ℕ) := ℝ × (Coord n → ℝ)

/-- The number that a rule gives a state. -/
def eval (e : Rule n) (x : Coord n → ℝ) : ℝ := e.1 + e.2 ⬝ᵥ x

/-- The states of one bit: the unit ball. -/
def unitBall (n : ℕ) : Set (Coord n → ℝ) := {x | x ⬝ᵥ x ≤ 1}

/-- A rule whose values on the unit ball all lie between 0 and 1. The definition states only
this bound. exact bit tests says that each such rule is a measurement, whose value at a state is the odds
of yes. This is `Ball.IsMeasurement` in dot-product coordinates. -/
def IsMeasurement (e : Rule n) : Prop := ∀ x ∈ unitBall n, 0 ≤ eval e x ∧ eval e x ≤ 1

/-- The rule that always says yes. -/
def sure : Rule n := (1, 0)

/-- "Yes along `a`": the odds `(1 + a ⬝ᵥ x) / 2` of Step 2. -/
def yes (a : Coord n → ℝ) : Rule n := (1 / 2, (1 / 2 : ℝ) • a)

/-- The rule that reads one coordinate of the state. -/
def axisRule (i : Coord n) : Rule n := (0, Pi.single i 1)

/-- "Yes along `a`" is a measurement when `a` lies in the ball. -/
theorem yes_isMeasurement {a : Coord n → ℝ} (ha : a ⬝ᵥ a ≤ 1) : IsMeasurement (yes a) := by
  intro x hx
  have hx' : x ⬝ᵥ x ≤ 1 := hx
  have h1 : 0 ≤ (a - x) ⬝ᵥ (a - x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : 0 ≤ (a + x) ⬝ᵥ (a + x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    dotProduct_comm x a] at h1 h2
  simp only [eval, yes, smul_dotProduct, smul_eq_mul]
  constructor <;> linarith

/-- A measurement `(α, a)` has `0 ≤ α` and `a ⬝ᵥ a ≤ α ^ 2`: test the center and the point of
the rim opposite to `a`. -/
theorem isMeasurement_bounds {α : ℝ} {a : Coord n → ℝ} (he : IsMeasurement ((α, a) : Rule n)) :
    0 ≤ α ∧ a ⬝ᵥ a ≤ α ^ 2 := by
  have h0 := (he 0 (by simp [unitBall])).1
  simp only [eval, dotProduct_zero, add_zero] at h0
  refine ⟨h0, ?_⟩
  have hs : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases hs.eq_or_lt with h | h
  · rw [← h]
    positivity
  · set r := Real.sqrt (a ⬝ᵥ a)
    have hr : 0 < r := Real.sqrt_pos.mpr h
    have hrr : r ^ 2 = a ⬝ᵥ a := Real.sq_sqrt hs
    have hx : -(1 / r) • a ∈ unitBall n := by
      change (-(1 / r) • a) ⬝ᵥ (-(1 / r) • a) ≤ 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrr]
      have hone : -(1 / r) * (-(1 / r) * r ^ 2) = 1 := by field_simp
      rw [hone]
    have h1 := (he _ hx).1
    simp only [eval, dotProduct_smul, smul_eq_mul] at h1
    rw [← hrr] at h1
    have h2 : -(1 / r) * r ^ 2 = -r := by field_simp
    rw [← hrr]
    exact pow_le_pow_left₀ hr.le (by linarith) 2

/-- **Measurements are built from "yes along `u`".** A straight-line function of rules that is
not negative on "yes along `u`" for every unit vector `u` is not negative on any measurement.
The reason: a measurement `(α, a)` has `r ≤ α`, where `r = √(a ⬝ᵥ a)` is the length of `a`. So
it is `α - r` times the sure rule plus `2 r` times "yes along `a / r`", and the sure rule is
"yes along the pole" plus "yes against the pole". -/
theorem nonneg_of_isMeasurement (L : Rule n →ₗ[ℝ] ℝ)
    (hL : ∀ u : Coord n → ℝ, u ⬝ᵥ u = 1 → 0 ≤ L (yes u)) {e : Rule n} (he : IsMeasurement e) :
    0 ≤ L e := by
  obtain ⟨α, a⟩ := e
  obtain ⟨hα, hsq⟩ := isMeasurement_bounds he
  have hsure : (sure : Rule n) = yes (pole n) + yes (-pole n) := by
    refine Prod.ext ?_ ?_
    · simp only [sure, yes, Prod.fst_add]
      norm_num
    · simp only [sure, yes, Prod.snd_add, smul_neg, add_neg_cancel]
  have hs : 0 ≤ L sure := by
    rw [hsure, map_add]
    exact add_nonneg (hL _ pole_dotProduct_pole)
      (hL _ (by rw [neg_dotProduct_neg, pole_dotProduct_pole]))
  have ha0 : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases ha0.eq_or_lt with h | h
  · have ha : a = 0 := dotProduct_self_eq_zero.mp h.symm
    subst ha
    have he' : ((α, 0) : Rule n) = α • sure := by simp [sure]
    rw [he', map_smul, smul_eq_mul]
    exact mul_nonneg hα hs
  · set r := Real.sqrt (a ⬝ᵥ a)
    have hr0 : 0 < r := Real.sqrt_pos.mpr h
    have hrr : r ^ 2 = a ⬝ᵥ a := Real.sq_sqrt ha0
    have hrα : r ≤ α := (Real.sqrt_le_left hα).mpr hsq
    have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
    have hu : (r⁻¹ • a) ⬝ᵥ (r⁻¹ • a) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrr]
      field_simp
    have he' : ((α, a) : Rule n) = (α - r) • sure + (2 * r) • yes (r⁻¹ • a) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, sure, yes, smul_eq_mul]
        ring
      · funext i
        simp only [Prod.snd_add, Prod.smul_snd, sure, yes, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul]
        linear_combination (-(a i)) * hri
    rw [he', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith) hs) (mul_nonneg (by linarith) (hL _ hu))

/-! ## The table of a pair -/

/-- **The table of a pair.** For the triple `ω = (x, y, T)`, the odds that the rule `e` on the
first bit and the rule `f` on the second both say yes. It is bilinear in the two rules, because
odds follow mixtures of measurements on either bit. -/
def odds (ω : Pair n) : Rule n →ₗ[ℝ] Rule n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun e f => e.1 * f.1 + f.1 * (e.2 ⬝ᵥ ω.1) + e.1 * (f.2 ⬝ᵥ ω.2.1) +
      e.2 ⬝ᵥ (ω.2.2 *ᵥ f.2))
    (fun e e' f => by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
    (fun c e f => by simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
    (fun e f f' => by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Matrix.mulVec_add]
      ring)
    (fun c e f => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
        Matrix.mulVec_smul, smul_eq_mul]
      ring)

/-- The table, written out. -/
theorem odds_apply (ω : Pair n) (e f : Rule n) :
    odds ω e f = e.1 * f.1 + f.1 * (e.2 ⬝ᵥ ω.1) + e.1 * (f.2 ⬝ᵥ ω.2.1) +
      e.2 ⬝ᵥ (ω.2.2 *ᵥ f.2) :=
  rfl

/-- **The weight is four times the odds.** `weight ω a b` is four times the odds that the
first bit says yes along `a` and the second says yes along `b`. -/
theorem odds_yes (ω : Pair n) (a b : Coord n → ℝ) :
    odds ω (yes a) (yes b) = weight ω a b / 4 := by
  simp only [odds_apply, yes, weight, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul,
    smul_eq_mul]
  ring

/-- The triple read from a table: the odds of each coordinate rule with the sure rule give the
two states, and the odds of two coordinate rules give the table of correlations. -/
def tripleOf (B : Rule n →ₗ[ℝ] Rule n →ₗ[ℝ] ℝ) : Pair n :=
  (fun i => B (axisRule i) sure, fun j => B sure (axisRule j),
    Matrix.of fun i j => B (axisRule i) (axisRule j))

private theorem odds_sure_sure (ω : Pair n) : odds ω sure sure = 1 := by
  simp [odds_apply, sure]

private theorem odds_axis_sure (ω : Pair n) (i : Coord n) :
    odds ω (axisRule i) sure = ω.1 i := by
  simp [odds_apply, axisRule, sure]

private theorem odds_sure_axis (ω : Pair n) (j : Coord n) :
    odds ω sure (axisRule j) = ω.2.1 j := by
  simp [odds_apply, axisRule, sure]

private theorem odds_axis_axis (ω : Pair n) (i j : Coord n) :
    odds ω (axisRule i) (axisRule j) = ω.2.2 i j := by
  simp [odds_apply, axisRule]

/-- A triple is read back from its own table. With `odds_tripleOf`, each bilinear table that
gives the two sure rules odds one belongs to exactly one triple. -/
theorem tripleOf_odds (ω : Pair n) : tripleOf (odds ω) = ω :=
  Prod.ext (funext fun i => odds_axis_sure ω i)
    (Prod.ext (funext fun j => odds_sure_axis ω j)
      (Matrix.ext fun i j => odds_axis_axis ω i j))

/-- **A state of the pair is a triple.** By local tomography a state of the pair is fixed by its table: the
odds of "yes and yes" for each rule on the first bit and each rule on the second. Every
bilinear table that gives the two sure rules odds one is the table of a triple, namely the
triple read from it. By `tripleOf_odds` no other triple has that table. -/
theorem odds_tripleOf (B : Rule n →ₗ[ℝ] Rule n →ₗ[ℝ] ℝ) (hB : B sure sure = 1) :
    odds (tripleOf B) = B := by
  have h1 : ∀ u, (Module.Basis.singleton Unit ℝ).prod (Pi.basisFun ℝ (Coord n)) (Sum.inl u) =
      (sure : Rule n) := by
    intro u
    simp [sure]
  have h2 : ∀ i, (Module.Basis.singleton Unit ℝ).prod (Pi.basisFun ℝ (Coord n)) (Sum.inr i) =
      axisRule i := by
    intro i
    simp [axisRule]
  refine LinearMap.ext_basis ((Module.Basis.singleton Unit ℝ).prod (Pi.basisFun ℝ (Coord n)))
    ((Module.Basis.singleton Unit ℝ).prod (Pi.basisFun ℝ (Coord n))) fun k l => ?_
  rcases k with u | i <;> rcases l with v | j
  · rw [h1, hB, odds_sure_sure]
  · rw [h1, h2, odds_sure_axis]
    rfl
  · rw [h1, h2, odds_axis_sure]
    rfl
  · rw [h2, h2, odds_axis_axis]
    rfl

/-- **Turning the balls moves the rules instead.** The odds of a turned state for the rules
`e` and `f` are the odds of the old state for the rules whose vectors are multiplied by the
transposed turns: `e.2 ᵥ* aboutPole R = (aboutPole R)ᵀ *ᵥ e.2`, and the same for `f`. Any two
matrices `R` and `S` will do. -/
theorem odds_turn (ω : Pair n) (R S : Matrix (Fin n) (Fin n) ℝ) (e f : Rule n) :
    odds (turn R S ω) e f = odds ω (e.1, e.2 ᵥ* aboutPole R) (f.1, f.2 ᵥ* aboutPole S) := by
  have h : e.2 ⬝ᵥ ((aboutPole R * ω.2.2 * (aboutPole S)ᵀ) *ᵥ f.2) =
      (e.2 ᵥ* aboutPole R) ⬝ᵥ (ω.2.2 *ᵥ (f.2 ᵥ* aboutPole S)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose]
  rw [odds_apply, odds_apply, turn_apply]
  dsimp only
  rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, h]

/-! ## Nonnegative joint weights -/

/-- **Nonnegative joint weights, from the product measurements.** Suppose each state of the
pair gives nonnegative odds to "yes and yes" for every pair of measurements, one on each bit.
Then `weight` is never negative on unit vectors. This is the first assumption of
`ThreeDimensions.interacting_bits_force_three_dimensions`. The converse also holds
(`products_of_weight_nonneg`), so the two conditions are equivalent. The content is
`odds_yes`: `weight ω a b / 4` is the odds of "yes along `a`" and "yes along `b`". -/
theorem weight_nonneg_of_products {𝒮 : Set (Pair n)}
    (hprod : ∀ ω ∈ 𝒮, ∀ e f : Rule n, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f) :
    ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b := by
  intro ω hω a b ha hb
  have h := hprod ω hω (yes a) (yes b) (yes_isMeasurement ha.le) (yes_isMeasurement hb.le)
  rw [odds_yes] at h
  linarith

/-- **Product measurements, from nonnegative joint weights.** The converse of
`weight_nonneg_of_products`. If `weight` is never negative on unit vectors, every pair of
measurements, one on each bit, gets nonnegative odds of "yes and yes". Each measurement is a
nonnegative combination of rules "yes along `u`" with `u` a unit vector
(`nonneg_of_isMeasurement`), and for two such rules the odds are `weight / 4` (`odds_yes`). -/
theorem products_of_weight_nonneg {𝒮 : Set (Pair n)}
    (hP : ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b) :
    ∀ ω ∈ 𝒮, ∀ e f : Rule n, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f := by
  intro ω hω e f he hf
  have hyes : ∀ u : Coord n → ℝ, u ⬝ᵥ u = 1 → 0 ≤ odds ω (yes u) f := by
    intro u hu
    refine nonneg_of_isMeasurement (odds ω (yes u)) (fun v hv => ?_) hf
    rw [odds_yes]
    linarith [hP ω hω u v hu hv]
  exact nonneg_of_isMeasurement ((odds ω).flip f) hyes he

/-- **The two forms of the first assumption are equivalent.** Nonnegative odds for every pair
of measurements, one on each bit, is the same as a `weight` that is never negative on unit
vectors. -/
theorem products_iff_weight_nonneg (𝒮 : Set (Pair n)) :
    (∀ ω ∈ 𝒮, ∀ e f : Rule n, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f) ↔
      ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b :=
  ⟨weight_nonneg_of_products, products_of_weight_nonneg⟩

/-! ## the subspace conditions for the pair -/

/-- The shared bit in the words of the subspace conditions: the outcomes `01` and `10` have odds zero. -/
theorem mem_sharedBit_iff_odds {𝒮 : Set (Pair n)} {ω : Pair n} :
    ω ∈ sharedBit 𝒮 ↔ ω ∈ 𝒮 ∧ odds ω (yes (pole n)) (yes (-pole n)) = 0 ∧
      odds ω (yes (-pole n)) (yes (pole n)) = 0 := by
  simp only [sharedBit, Set.mem_ofPred_eq, odds_yes]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, by rw [h1]; norm_num, by rw [h2]; norm_num⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, by linarith, by linarith⟩

/-- **the subspace conditions for the pair.** A pair of bits has four levels, `00`, `01`, `10` and `11`. By the subspace conditions the
states that never read `01` or `10` behave exactly like a system with two levels, a bit. In
ball coordinates: an injective straight-line map carries the ball of a bit onto them. -/
def SharedIsBit (𝒮 : Set (Pair n)) : Prop :=
  ∃ f : (Coord n → ℝ) →ᵃ[ℝ] Pair n, Function.Injective f ∧ f '' unitBall n = sharedBit 𝒮

/-- An injective straight-line image of a set with an inside spans as many dimensions as the
space the set lives in. -/
theorem finrank_vectorSpan_image {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] {S : Set V}
    (hS : (interior S).Nonempty) (f : V →ᵃ[ℝ] W) (hf : Function.Injective f) :
    Module.finrank ℝ (vectorSpan ℝ (f '' S)) = Module.finrank ℝ V := by
  have hspan : affineSpan ℝ S = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior (hS.mono (interior_mono (subset_convexHull ℝ S)))
  have hvec : vectorSpan ℝ S = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V V hspan
  rw [← AffineMap.map_vectorSpan, hvec, Submodule.map_top,
    LinearMap.finrank_range_of_inj ((AffineMap.linear_injective_iff f).mpr hf)]

/-- The unit ball has an inside. -/
theorem unitBall_interior : (interior (unitBall n)).Nonempty := by
  have hopen : IsOpen {x : Coord n → ℝ | x ⬝ᵥ x < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hsub : {x : Coord n → ℝ | x ⬝ᵥ x < 1} ⊆ unitBall n :=
    fun x (hx : x ⬝ᵥ x < 1) => show x ⬝ᵥ x ≤ 1 from hx.le
  exact ⟨0, interior_maximal hsub hopen (by simp)⟩

private theorem finrank_coord : Module.finrank ℝ (Coord n → ℝ) = n + 1 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
    add_comm]

/-- **The dimension of the shared face, from the subspace conditions.** If the states that never read `01` or `10`
form a bit, they span `n + 1` dimensions, as many as a bit. This is the third assumption of
`ThreeDimensions.interacting_bits_force_three_dimensions`. -/
theorem sharedBit_dimension {𝒮 : Set (Pair n)} (h : SharedIsBit 𝒮) :
    Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1 := by
  obtain ⟨f, hf, himg⟩ := h
  rw [← himg, finrank_vectorSpan_image unitBall_interior f hf, finrank_coord]

/-! ## The theorem from product measurements and the subspace conditions -/

/-- **Two bits that share a bit live in at most three dimensions.** This is
`ThreeDimensions.interacting_bits_force_three_dimensions` with two of its three assumptions
restated. `hprod`: every state of the pair gives nonnegative odds to "yes and yes" for every
pair of measurements, one on each bit, where by exact bit tests the measurements of one bit are the rules
with values from 0 to 1 on the ball. `hSubspace`: by the subspace conditions the states that never read `01` or `10` form
a bit. Here `hL` allows every rotation about either pole. For the bound from pure-state reachability
and locality in odd dimension, see `SphereRecovery.shared_bit_bound`. -/
theorem link_needs_three (𝒮 : Set (Pair n))
    (hprod : ∀ ω ∈ 𝒮, ∀ e f : Rule n, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f)
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮)
    (hSubspace : SharedIsBit 𝒮) : n + 1 ≤ 3 :=
  interacting_bits_force_three_dimensions 𝒮 (weight_nonneg_of_products hprod) hL
    (sharedBit_dimension hSubspace)

/-- **The bit has three dimensions, from pairs.** `link_needs_three` gives `n + 1 ≤ 3`. A
continuous path of rotations from the identity to a flip of the pole gives `2 ≤ n + 1`. pure-state reachability
supplies such a path (`AffineBit.Round.smooth_flip`), but here the path is a hypothesis. A
count `K` that multiplies and grows, with `n + 2` numbers for a bit, allows only the dimensions
`2 ^ r - 1`. Only three is left. The hypotheses `hprod` and `hSubspace` restate exact bit tests and the subspace conditions as in
`link_needs_three`, and `hL` gives all pole rotations. The count `K`, its two laws and its
value `K 2 = n + 2` are hypotheses here (`bit_has_three_dimensions_of_spans` takes the laws
from local tomography and the subspace conditions). -/
theorem bit_has_three_dimensions_of_pairs (𝒮 : Set (Pair n))
    (hprod : ∀ ω ∈ 𝒮, ∀ e f : Rule n, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f)
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮)
    (hSubspace : SharedIsBit 𝒮)
    (R : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hR : ∀ t, (R t)ᵀ * R t = 1) (hcont : ∀ i j, Continuous fun t => R t i j)
    (h0 : R 0 = 1) (hflip : (R 1).mulVec (axis (n + 1)) = -axis (n + 1))
    (K : ℕ → ℕ) (hmul : Counting.CountMultiplies K) (hmono : Counting.CountIncreases K)
    (hK : K 2 = n + 1 + 1) : n + 1 = 3 :=
  bit_has_three_dimensions_of_count 𝒮 (weight_nonneg_of_products hprod) hL
    (sharedBit_dimension hSubspace) R hR hcont h0 hflip K hmul hmono hK

/-- **The same, with the count taken from spans of weighted preparations.** `StateCount`
derives the counting laws from local tables (local tomography, `h2`) and proper faces (the subspace conditions, `h3`). The chart
`C` says that the weighted preparations of the system with two levels, `F 2`, form the cone
over the unit ball used here, so a bit needs `n + 2` numbers. No theorem supplies `C` yet: it
is a hypothesis. The set `𝒮` of states of the pair is any set of triples: it is not tied to
`F 4`, the system with four levels. the subspace conditions enters in two separate forms, as `h3` (a new level is a
proper face) and as `hSubspace` (the states of the pair that never read `01` or `10` form a bit). The
assumption `hL` gives all pole rotations, as in `link_needs_three`. -/
theorem bit_has_three_dimensions_of_spans (F : ℕ → StateCount.System)
    (h2 : ∀ a b, 1 ≤ a → 1 ≤ b → StateCount.LocalTables (F a) (F b) (F (a * b)))
    (h3 : ∀ m, 1 ≤ m → StateCount.ProperFace (F m) (F (m + 1)))
    (C : StateCount.WeightedChart (F 2) (unitBall n)) (𝒮 : Set (Pair n))
    (hprod : ∀ ω ∈ 𝒮, ∀ e f : Rule n, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f)
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮)
    (hSubspace : SharedIsBit 𝒮)
    (R : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hR : ∀ t, (R t)ᵀ * R t = 1) (hcont : ∀ i j, Continuous fun t => R t i j)
    (h0 : R 0 = 1) (hflip : (R 1).mulVec (axis (n + 1)) = -axis (n + 1)) : n + 1 = 3 := by
  have hK : StateCount.K F 2 = n + 1 + 1 := by
    rw [StateCount.count_bit F C unitBall_interior, finrank_coord]
  exact bit_has_three_dimensions_of_pairs 𝒮 hprod hL hSubspace R hR hcont h0 hflip (StateCount.K F)
    (StateCount.count_multiplies F h2) (StateCount.count_increases F h3) hK

/-! ## The odds of two qubits -/

open scoped Kronecker ComplexOrder

/-- The matrix of a rule on a qubit: `α + a ⬝ σ`, with the pole along `σz`. -/
def ruleMatrix (e : Rule 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (e.1 : ℂ) • 1 + ∑ i, (e.2 i : ℂ) • pauli i

private theorem ruleMatrix_sure : ruleMatrix sure = 1 := by
  simp [ruleMatrix, sure]

private theorem ruleMatrix_axis (i : Coord 2) : ruleMatrix (axisRule i) = pauli i := by
  simp [ruleMatrix, axisRule, Pi.single_apply]

private theorem ruleMatrix_eq_smul_rho (α : ℝ) (a : Coord 2 → ℝ) (hα : α ≠ 0) :
    ruleMatrix (α, a) = ((2 * α : ℝ) : ℂ) •
      Qubit.ρ (a (Sum.inr 0) / α) (a (Sum.inr 1) / α) (a (Sum.inl ()) / α) := by
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  rw [Qubit.ρ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ruleMatrix, Fintype.sum_sum_type, Fin.sum_univ_two, pauli_zero, pauli_one, pauli_pole,
      Qubit.σx, Qubit.σy, Qubit.σz] <;> field_simp <;> ring

/-- A rule that is a measurement has a positive semidefinite matrix. -/
theorem ruleMatrix_posSemidef {e : Rule 2} (he : IsMeasurement e) :
    (ruleMatrix e).PosSemidef := by
  obtain ⟨α, a⟩ := e
  obtain ⟨hα0, hsq⟩ := isMeasurement_bounds he
  rcases hα0.eq_or_lt with hα | hα
  · subst hα
    have hs : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have ha : a = 0 := dotProduct_self_eq_zero.mp (le_antisymm (hsq.trans (by norm_num)) hs)
    subst ha
    have h0 : ruleMatrix ((0 : ℝ), (0 : Coord 2 → ℝ)) = 0 := by simp [ruleMatrix]
    rw [h0]
    exact Matrix.PosSemidef.zero
  · rw [ruleMatrix_eq_smul_rho α a hα.ne']
    refine Matrix.PosSemidef.smul ?_ (Complex.zero_le_real.mpr (by positivity))
    rw [Qubit.ρ_posSemidef_iff, div_pow, div_pow, div_pow, ← add_div, ← add_div,
      div_le_one₀ (by positivity)]
    have h2 := dotProduct_self_two a
    linarith

private theorem ruleMatrix_add (e e' : Rule 2) :
    ruleMatrix (e + e') = ruleMatrix e + ruleMatrix e' := by
  simp only [ruleMatrix, Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.ofReal_add, add_smul,
    Finset.sum_add_distrib]
  abel

private theorem ruleMatrix_smul (c : ℝ) (e : Rule 2) :
    ruleMatrix (c • e) = (c : ℂ) • ruleMatrix e := by
  simp only [ruleMatrix, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, mul_smul, smul_add, Finset.smul_sum]

/-- The trace rule for two qubits, as a table: the odds that the rule `e` on the first qubit
and the rule `f` on the second both say yes. -/
def traceTable (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Rule 2 →ₗ[ℝ] Rule 2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun e f => (ρ * (ruleMatrix e ⊗ₖ ruleMatrix f)).trace.re)
    (fun e e' f => by
      simp only [ruleMatrix_add, Matrix.add_kronecker, Matrix.mul_add, Matrix.trace_add,
        Complex.add_re])
    (fun c e f => by
      simp only [ruleMatrix_smul, Matrix.smul_kronecker, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul])
    (fun e f f' => by
      simp only [ruleMatrix_add, Matrix.kronecker_add, Matrix.mul_add, Matrix.trace_add,
        Complex.add_re])
    (fun c e f => by
      simp only [ruleMatrix_smul, Matrix.kronecker_smul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul])

/-- The trace rule, written out. -/
theorem traceTable_apply (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (e f : Rule 2) :
    traceTable ρ e f = (ρ * (ruleMatrix e ⊗ₖ ruleMatrix f)).trace.re :=
  rfl

/-- The triple read from the trace rule is the ball data of the matrix. -/
theorem tripleOf_traceTable (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    tripleOf (traceTable ρ) = blochPair ρ := by
  simp only [tripleOf, traceTable_apply, ruleMatrix_axis, ruleMatrix_sure]
  rfl

/-- **The odds of two qubits are the trace rule.** For a two-qubit matrix of trace one, the
table of its ball data gives the rules `e` and `f` the real part of `tr(ρ (E ⊗ F))`, where `E`
and `F` are the matrices of the two rules. -/
theorem odds_blochPair (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (htr : ρ.trace = 1)
    (e f : Rule 2) :
    odds (blochPair ρ) e f = (ρ * (ruleMatrix e ⊗ₖ ruleMatrix f)).trace.re := by
  have h1 : traceTable ρ sure sure = 1 := by
    rw [traceTable_apply, ruleMatrix_sure, Matrix.one_kronecker_one, Matrix.mul_one, htr,
      Complex.one_re]
  rw [← tripleOf_traceTable, odds_tripleOf _ h1, traceTable_apply]

/-- **Two qubits give nonnegative odds to every pair of measurements.** -/
theorem qubit_products {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) {e f : Rule 2} (he : IsMeasurement e) (hf : IsMeasurement f) :
    0 ≤ odds (blochPair ρ) e f := by
  rw [odds_blochPair ρ htr]
  exact (Capacity.trace_mul_posSemidef_nonneg ρ _ hρ
    ((ruleMatrix_posSemidef he).kronecker (ruleMatrix_posSemidef hf))).1

/-- The states of two qubits, in ball coordinates: the ball data of every positive
semidefinite 4 by 4 matrix of trace one. -/
def qubitPairs : Set (Pair 2) := blochPair '' {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

/-- Every state of two qubits gives nonnegative odds to every pair of measurements, one on
each qubit. -/
theorem qubitPairs_products :
    ∀ ω ∈ qubitPairs, ∀ e f : Rule 2, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f := by
  rintro _ ⟨ρ, ⟨hρ, htr⟩, rfl⟩ e f he hf
  exact qubit_products hρ htr he hf

/-! ## Turning two qubits about their poles -/

/-- The rotation of the plane by the angle `θ`. -/
def planeTurn (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- Every rotation of the plane turns it by some angle. -/
theorem exists_planeTurn {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : ∃ θ : ℝ, Q = planeTurn θ := by
  obtain ⟨h11, h10, hsq⟩ := rotation_two hQ
  have hnorm : ‖(⟨Q 0 0, Q 1 0⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, h10,
      show Q 0 0 * Q 0 0 + -Q 0 1 * -Q 0 1 = 1 by linear_combination hsq, Real.sqrt_one]
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp hnorm
  have hc : Real.cos θ = Q 0 0 := by
    have h := congrArg Complex.re hθ
    rwa [Complex.exp_ofReal_mul_I_re] at h
  have hs : Real.sin θ = Q 1 0 := by
    have h := congrArg Complex.im hθ
    rwa [Complex.exp_ofReal_mul_I_im] at h
  refine ⟨θ, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeTurn] <;> linarith

/-- The matrix of a rule `(α, a)` is twice the qubit matrix of the point `a`, plus `α - 1`
times the identity. -/
private theorem ruleMatrix_eq_two_rho (α : ℝ) (a : Coord 2 → ℝ) :
    ruleMatrix (α, a) = (2 : ℂ) • Qubit.ρ (a (Sum.inr 0)) (a (Sum.inr 1)) (a (Sum.inl ())) +
      ((α - 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Qubit.ρ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ruleMatrix, Fintype.sum_sum_type, Fin.sum_univ_two, pauli_zero, pauli_one, pauli_pole,
      Qubit.σx, Qubit.σy, Qubit.σz] <;> ring

/-- Conjugating the matrix of a rule by `U θ` turns the vector of the rule: the result is the
matrix of the rule whose vector is multiplied by the transposed turn about the pole. -/
private theorem conj_ruleMatrix (θ : ℝ) (e : Rule 2) :
    (Qubit.U θ)ᴴ * ruleMatrix e * Qubit.U θ =
      ruleMatrix (e.1, e.2 ᵥ* aboutPole (planeTurn θ)) := by
  obtain ⟨α, a⟩ := e
  dsimp only
  have hrot := Qubit.U_rotates (-θ) (a (Sum.inr 0)) (a (Sum.inr 1)) (a (Sum.inl ()))
  rw [← Qubit.U_conjTranspose, Matrix.conjTranspose_conjTranspose] at hrot
  have hv : Qubit.ρ ((a ᵥ* aboutPole (planeTurn θ)) (Sum.inr 0))
      ((a ᵥ* aboutPole (planeTurn θ)) (Sum.inr 1)) ((a ᵥ* aboutPole (planeTurn θ)) (Sum.inl ())) =
      (Qubit.U θ)ᴴ * Qubit.ρ (a (Sum.inr 0)) (a (Sum.inr 1)) (a (Sum.inl ())) * Qubit.U θ := by
    rw [hrot]
    congr 1 <;>
      simp [Matrix.vecMul, dotProduct, aboutPole, planeTurn, Fintype.sum_sum_type,
        Fin.sum_univ_two]
  rw [ruleMatrix_eq_two_rho, ruleMatrix_eq_two_rho, hv]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Qubit.U_unitary]

private theorem conj_kronecker (A B E F : Matrix (Fin 2) (Fin 2) ℂ) :
    (A ⊗ₖ B)ᴴ * (E ⊗ₖ F) * (A ⊗ₖ B) = (Aᴴ * E * A) ⊗ₖ (Bᴴ * F * B) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]

private theorem trace_conj_rules (W ρ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (W * ρ * Wᴴ * X).trace = (ρ * (Wᴴ * X * W)).trace := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm W]
  simp only [Matrix.mul_assoc]

/-- **Turns of the two balls are unitary changes of two qubits.** Conjugating a two-qubit
state by `U θ ⊗ U φ` turns the ball of its first qubit about the pole by `planeTurn θ` and the
ball of its second qubit by `planeTurn φ`. Here `U θ` is the unitary matrix of Step 4 that turns
the ball of one qubit by the angle `θ`. -/
theorem turn_blochPair (θ φ : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (htr : ρ.trace = 1) :
    turn (planeTurn θ) (planeTurn φ) (blochPair ρ) =
      blochPair ((Qubit.U θ ⊗ₖ Qubit.U φ) * ρ * (Qubit.U θ ⊗ₖ Qubit.U φ)ᴴ) := by
  have h : odds (turn (planeTurn θ) (planeTurn φ) (blochPair ρ)) =
      traceTable ((Qubit.U θ ⊗ₖ Qubit.U φ) * ρ * (Qubit.U θ ⊗ₖ Qubit.U φ)ᴴ) := by
    refine LinearMap.ext fun e => LinearMap.ext fun f => ?_
    rw [traceTable_apply, odds_turn, odds_blochPair ρ htr, trace_conj_rules, conj_kronecker,
      conj_ruleMatrix, conj_ruleMatrix]
  calc turn (planeTurn θ) (planeTurn φ) (blochPair ρ)
      = tripleOf (odds (turn (planeTurn θ) (planeTurn φ) (blochPair ρ))) :=
        (tripleOf_odds _).symm
    _ = blochPair ((Qubit.U θ ⊗ₖ Qubit.U φ) * ρ * (Qubit.U θ ⊗ₖ Qubit.U φ)ᴴ) := by
        rw [h, tripleOf_traceTable]

private theorem conj_isState {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (θ φ : ℝ) :
    ((Qubit.U θ ⊗ₖ Qubit.U φ) * ρ * (Qubit.U θ ⊗ₖ Qubit.U φ)ᴴ).PosSemidef ∧
      ((Qubit.U θ ⊗ₖ Qubit.U φ) * ρ * (Qubit.U θ ⊗ₖ Qubit.U φ)ᴴ).trace = 1 := by
  refine ⟨hρ.mul_mul_conjTranspose_same _, ?_⟩
  have hW : (Qubit.U θ ⊗ₖ Qubit.U φ)ᴴ * (Qubit.U θ ⊗ₖ Qubit.U φ) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Qubit.U_unitary,
      Qubit.U_unitary, Matrix.one_kronecker_one]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul, htr]

/-- **Two qubits can be turned about their poles independently.** For any two rotations `R`
and `S` of the plane, turning the first ball by `R` and the second by `S` about their poles
carries every state of two qubits to a state of two qubits. The turned state is the old one
conjugated by `U θ ⊗ U φ` (`turn_blochPair`), which is again positive semidefinite with trace
one. -/
theorem qubitPairs_turn : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
    ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ ω ∈ qubitPairs,
      turn R S ω ∈ qubitPairs := by
  rintro R hR S hS _ ⟨ρ, ⟨hρ, htr⟩, rfl⟩
  obtain ⟨θ, rfl⟩ := exists_planeTurn hR
  obtain ⟨φ, rfl⟩ := exists_planeTurn hS
  exact ⟨_, conj_isState hρ htr θ φ, (turn_blochPair θ φ ρ htr).symm⟩

/-! ## The shared bit of two qubits -/

/-- The shared bit of two qubits lies among the states of two qubits. -/
theorem qubitShared_subset : qubitShared ⊆ qubitPairs := by
  intro ω hω
  obtain ⟨a, b, s, hball, rfl⟩ := (mem_qubitShared_iff ω).mp hω
  exact ⟨matchingState a b s, ⟨(matchingState_posSemidef_iff a b s).mpr hball,
    matchingState_trace a b s⟩, rfl⟩

private theorem shape_eq_layout_add (s : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    shape s M = layout (s, M) + shape 0 0 := by
  simp only [shape, layout_apply, Prod.mk_add_mk, zero_smul, add_zero, zero_add,
    Matrix.fromBlocks_add]

/-- The straight-line map that places the ball of a bit on the shared bit of two qubits:
height along the pole, and the table `[[a, b], [b, -a]]` across it. -/
def sharedPlace : (Coord 2 → ℝ) →ᵃ[ℝ] Pair 2 :=
  let read : Coord 2 → (Coord 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj
  (layout ∘ₗ (read (Sum.inl ())).prod
      (reflectionOf ∘ₗ (read (Sum.inr 0)).prod (read (Sum.inr 1)))).toAffineMap +
    AffineMap.const ℝ (Coord 2 → ℝ) (shape 0 0)

/-- The map at a point: the pole coordinate is the height, the other two give the table. -/
theorem sharedPlace_apply (x : Coord 2 → ℝ) :
    sharedPlace x = shape (x (Sum.inl ())) (reflectionOf (x (Sum.inr 0), x (Sum.inr 1))) := by
  rw [shape_eq_layout_add]
  rfl

/-- Two states of the shared bit are equal only when their heights and tables are equal. -/
theorem shape_inj {s t : ℝ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : shape s M = shape t N) : s = t ∧ M = N := by
  have h' : layout (s, M) = layout (t, N) := add_right_cancel (b := shape 0 0) (by
    rw [← shape_eq_layout_add, ← shape_eq_layout_add, h])
  exact Prod.mk.inj (layout_injective h')

/-- Different points of the ball go to different states of the shared bit. -/
theorem sharedPlace_injective : Function.Injective sharedPlace := by
  intro x y h
  rw [sharedPlace_apply, sharedPlace_apply] at h
  obtain ⟨h1, h2⟩ := shape_inj h
  obtain ⟨h3, h4⟩ := Prod.mk.inj (reflectionOf_injective h2)
  funext i
  rcases i with u | j
  · exact h1
  · fin_cases j
    · exact h3
    · exact h4

/-- The map carries the unit ball exactly onto the shared bit of two qubits. -/
theorem sharedPlace_unitBall : sharedPlace '' unitBall 2 = qubitShared := by
  ext ω
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ⬝ᵥ x ≤ 1 := hx
    rw [dotProduct_self_two] at hx'
    exact ⟨x (Sum.inl ()), (x (Sum.inr 0), x (Sum.inr 1)), hx', sharedPlace_apply x⟩
  · rintro ⟨s, p, hs, rfl⟩
    refine ⟨Sum.elim (fun _ => s) ![p.1, p.2], ?_, ?_⟩
    · rw [unitBall, Set.mem_ofPred_eq, dotProduct_self_two]
      simpa using hs
    · rw [sharedPlace_apply]
      simp

private theorem ruleMatrix_yes_pole : ruleMatrix (yes (pole 2)) = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ruleMatrix, yes, pole, pauli, Qubit.σz, Fintype.sum_sum_type]

private theorem ruleMatrix_yes_neg_pole : ruleMatrix (yes (-pole 2)) = !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ruleMatrix, yes, pole, pauli, Qubit.σz, Fintype.sum_sum_type]

private theorem trace_kronecker_01 (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (ρ * (!![1, 0; 0, 0] ⊗ₖ !![0, 0; 0, 1])).trace = ρ (0, 1) (0, 1) := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem trace_kronecker_10 (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (ρ * (!![0, 0; 0, 1] ⊗ₖ !![1, 0; 0, 0])).trace = ρ (1, 0) (1, 0) := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- For two qubits, the weight of "0 and 1" is four times the real part of the entry at `01`. -/
theorem weight_blochPair_01 (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (htr : ρ.trace = 1) :
    weight (blochPair ρ) (pole 2) (-pole 2) = 4 * (ρ (0, 1) (0, 1)).re := by
  have h := odds_yes (blochPair ρ) (pole 2) (-pole 2)
  rw [odds_blochPair ρ htr, ruleMatrix_yes_pole, ruleMatrix_yes_neg_pole,
    trace_kronecker_01] at h
  linarith

/-- For two qubits, the weight of "1 and 0" is four times the real part of the entry at `10`. -/
theorem weight_blochPair_10 (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (htr : ρ.trace = 1) :
    weight (blochPair ρ) (-pole 2) (pole 2) = 4 * (ρ (1, 0) (1, 0)).re := by
  have h := odds_yes (blochPair ρ) (-pole 2) (pole 2)
  rw [odds_blochPair ρ htr, ruleMatrix_yes_pole, ruleMatrix_yes_neg_pole,
    trace_kronecker_10] at h
  linarith

/-- A diagonal entry of a positive semidefinite matrix with real part zero is zero. -/
theorem posSemidef_diag_eq_zero {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {p : ι}
    (hp : (A p p).re = 0) : A p p = 0 := by
  have h := hA.diag_nonneg (i := p)
  rw [Complex.le_def] at h
  apply Complex.ext
  · simpa using hp
  · simpa using h.2.symm

/-- A positive semidefinite matrix with a zero diagonal entry has a zero column there. -/
theorem posSemidef_col_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) {p : ι} (hp : A p p = 0) (q : ι) : A q p = 0 := by
  have h : star (Pi.single p (1 : ℂ)) ⬝ᵥ A *ᵥ Pi.single p 1 = 0 := by
    rw [Pi.star_single, star_one, single_one_dotProduct, mulVec_single_one]
    exact hp
  have h2 := congrFun ((hA.dotProduct_mulVec_zero_iff _).mp h) q
  rwa [mulVec_single_one] at h2

/-- A positive semidefinite matrix with a zero diagonal entry has a zero row there. -/
theorem posSemidef_row_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) {p : ι} (hp : A p p = 0) (q : ι) : A p q = 0 := by
  rw [← hA.isHermitian.apply p q, posSemidef_col_eq_zero hA hp q, star_zero]

/-- A two-qubit state that never reads `01` or `10` is a one-qubit matrix on `00` and `11`. -/
theorem eq_onMatching_of_diag_zero {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (h01 : ρ (0, 1) (0, 1) = 0) (h10 : ρ (1, 0) (1, 0) = 0) :
    ∃ M, ρ = onMatching M := by
  refine ⟨ρ.submatrix (fun i : Fin 2 => (i, i)) (fun i => (i, i)), ?_⟩
  have hr01 := posSemidef_row_eq_zero hρ h01
  have hc01 := posSemidef_col_eq_zero hρ h01
  have hr10 := posSemidef_row_eq_zero hρ h10
  have hc10 := posSemidef_col_eq_zero hρ h10
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [onMatching, hr01, hc01, hr10, hc10]

/-- Among all states of two qubits, those that never read `01` or `10` are exactly the shared
bit `qubitShared`. -/
theorem sharedBit_qubitPairs : sharedBit qubitPairs = qubitShared := by
  ext ω
  constructor
  · rintro ⟨⟨ρ, ⟨hρ, htr⟩, rfl⟩, h1, h2⟩
    rw [weight_blochPair_01 ρ htr] at h1
    rw [weight_blochPair_10 ρ htr] at h2
    obtain ⟨M, rfl⟩ := eq_onMatching_of_diag_zero hρ (posSemidef_diag_eq_zero hρ (by linarith))
      (posSemidef_diag_eq_zero hρ (by linarith))
    rw [onMatching_posSemidef_iff] at hρ
    rw [onMatching_trace] at htr
    obtain ⟨⟨x, y, z⟩, hxyz, -⟩ := Qubit.hermitian_trace_one M hρ.isHermitian htr
    have hM : M = Qubit.ρ x y z := hxyz
    subst hM
    have hball := (Qubit.ρ_posSemidef_iff x y z).mp hρ
    exact (mem_qubitShared_iff _).mpr ⟨x, y, z, by linarith, rfl⟩
  · intro hω
    have h : ω ∈ sharedBit qubitShared := by
      rw [sharedBit_qubitShared]
      exact hω
    exact ⟨qubitShared_subset hω, h.2⟩

/-- **Two qubits meet the subspace conditions for the pair.** The states of two qubits that never read `01` or `10`
form a bit: `sharedPlace` carries the unit ball of a qubit onto them, injectively. -/
theorem qubitPairs_sharedIsBit : SharedIsBit qubitPairs :=
  ⟨sharedPlace, sharedPlace_injective, by rw [sharedBit_qubitPairs, sharedPlace_unitBall]⟩

/-- The shared bit of two qubits, taken as a set of states on its own, also meets the subspace conditions for the
pair. -/
theorem qubitShared_sharedIsBit : SharedIsBit qubitShared :=
  ⟨sharedPlace, sharedPlace_injective, by rw [sharedBit_qubitShared, sharedPlace_unitBall]⟩

/-! ## The hypotheses can hold together -/

/-- **All states of two qubits meet the hypotheses of `link_needs_three`.** The set
`qubitPairs` of all states of two qubits gives nonnegative odds to every pair of measurements
(`qubitPairs_products`), is carried into itself by every pair of turns about the poles
(`qubitPairs_turn`), and meets the subspace conditions for the pair (`qubitPairs_sharedIsBit`). Here `n = 2`, so the
ball has three dimensions. -/
theorem qubitPairs_satisfies_link_hypotheses :
    (∀ ω ∈ qubitPairs, ∀ e f : Rule 2, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f) ∧
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ ω ∈ qubitPairs,
        turn R S ω ∈ qubitPairs) ∧
    SharedIsBit qubitPairs :=
  ⟨qubitPairs_products, qubitPairs_turn, qubitPairs_sharedIsBit⟩

/-- `link_needs_three` applied to all states of two qubits. Its conclusion `2 + 1 ≤ 3` holds
with equality, so the hypotheses can hold together and the bound of three dimensions cannot
be lowered. -/
theorem qubitPairs_link_needs_three : 2 + 1 ≤ 3 :=
  link_needs_three qubitPairs qubitPairs_products qubitPairs_turn qubitPairs_sharedIsBit

/-- The shared bit of two qubits, taken as a set of states on its own, meets the same three
hypotheses. Its odds are not negative by `products_of_weight_nonneg`, since its weights are not
negative (`ThreeDimensions.qubitShared_weight_nonneg`). Its turns are
`ThreeDimensions.qubitShared_turn`, and the subspace conditions for the pair is `qubitShared_sharedIsBit`. -/
theorem qubitShared_satisfies_link_hypotheses :
    (∀ ω ∈ qubitShared, ∀ e f : Rule 2, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f) ∧
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ ω ∈ qubitShared,
        turn R S ω ∈ qubitShared) ∧
    SharedIsBit qubitShared :=
  ⟨products_of_weight_nonneg qubitShared_weight_nonneg, qubitShared_turn,
    qubitShared_sharedIsBit⟩

/-- A gradual half turn of a ball of three dimensions. At time `t` it turns the plane of the
last two coordinates by the angle `π t` and leaves the first coordinate alone. At `t = 1` the
pole `axis 3`, the last coordinate, points the other way. -/
def flipPath (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos (Real.pi * t), -Real.sin (Real.pi * t);
    0, Real.sin (Real.pi * t), Real.cos (Real.pi * t)]

private theorem flipPath_orthogonal (t : ℝ) : (flipPath t)ᵀ * flipPath t = 1 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi * t)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flipPath, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

private theorem flipPath_continuous (i j : Fin 3) : Continuous fun t => flipPath t i j := by
  fin_cases i <;> fin_cases j <;> simp [flipPath] <;> fun_prop

private theorem flipPath_zero : flipPath 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipPath]

private theorem flipPath_one : (flipPath 1).mulVec (axis 3) = -axis 3 := by
  ext i
  fin_cases i <;> simp [flipPath, axis, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **The hypotheses of `bit_has_three_dimensions_of_pairs` can hold together.** Take `n = 2`,
the set `qubitPairs` of all states of two qubits, the path `flipPath` that turns the pole of a
ball of three dimensions to its opposite, and the complex count `K N = N ^ 2`. Then all its
hypotheses hold: the three of `link_needs_three`, the four on the path, and the three on the
count. -/
theorem qubit_satisfies_pairs_hypotheses :
    (∀ ω ∈ qubitPairs, ∀ e f : Rule 2, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f) ∧
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ ω ∈ qubitPairs,
        turn R S ω ∈ qubitPairs) ∧
    SharedIsBit qubitPairs ∧
    (∀ t, (flipPath t)ᵀ * flipPath t = 1) ∧ (∀ i j, Continuous fun t => flipPath t i j) ∧
    flipPath 0 = 1 ∧ (flipPath 1).mulVec (axis 3) = -axis 3 ∧
    Counting.CountMultiplies Counting.Kcomplex ∧ Counting.CountIncreases Counting.Kcomplex ∧
    Counting.Kcomplex 2 = 2 + 1 + 1 :=
  ⟨qubitPairs_products, qubitPairs_turn, qubitPairs_sharedIsBit, flipPath_orthogonal,
    flipPath_continuous, flipPath_zero, flipPath_one, Counting.complex_multiplies,
    Counting.complex_increases, rfl⟩

/-- `bit_has_three_dimensions_of_pairs` applied to the hypotheses of
`qubit_satisfies_pairs_hypotheses`. It checks that those are exactly its hypotheses with
`n = 2`, where its conclusion `2 + 1 = 3` holds. -/
theorem qubit_bit_has_three_dimensions : 2 + 1 = 3 :=
  bit_has_three_dimensions_of_pairs qubitPairs qubitPairs_products qubitPairs_turn
    qubitPairs_sharedIsBit flipPath flipPath_orthogonal flipPath_continuous flipPath_zero
    flipPath_one Counting.Kcomplex Counting.complex_multiplies Counting.complex_increases rfl

end

end FromAxioms.TwoBits
