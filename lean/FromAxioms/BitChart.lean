import Mathlib
import FromAxioms.BitAxioms
import FromAxioms.Connections

/-!
# Step 2 to Step 4: the bit, in the coordinates of the Bloch ball

`BitAxioms.bit_is_a_ball_from_axioms` ends with a description of the state space `S` of a bit
in the space `V` where it lives: `S` is the set of states `s` with `B (s - c) (s - c) ≤ r ^ 2`,
for a dot product `B` that no symmetry changes, a center `c` that no symmetry moves, and a
radius `r > 0`. The dot product `B` is new. It need not be the one that `V` came with.

The results on the unit ball, in `Ball.lean` and `Connections.lean`, are stated in a space whose
own dot product does the measuring, with the center at the origin and radius 1. This file
moves the bit there. It builds one straight-line change of coordinates `T`, from `V` to the
ordinary space `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`), and checks that it carries every part of the
bit across.

* `exists_chart`: the change of coordinates. It sends the center to the origin, it turns `B`
  into `r ^ 2` times the ordinary dot product, and so it sends the state space onto the closed
  unit ball.
* `symmetry_is_isometry`: in the new coordinates every symmetry is a linear map that keeps all
  lengths, a rotation possibly with a mirror flip.
* `measurement_in_chart`, `measurement_of_chart`: the yes or no measurements of the bit are
  exactly the rules `x ↦ α + ⟪w, x⟫` with `Ball.IsMeasurement α w`, read in the new coordinates.
* `trace_rule_in_chart`: a measurement that tells two states apart for sure gives, on every
  state, the odds of the two by two trace rule. This uses
  `Connections.trace_of_separating_measurement`.
* `bit_is_the_bloch_ball`: all of this at once, from the hypotheses of
  `bit_is_a_ball_from_axioms` together with the dimension 3.
* `isometries_satisfy_hypotheses`, `bloch_ball_example`: the closed unit ball in `ℝ³`, with the
  group of all linear maps that keep lengths, meets every hypothesis. So the main theorem is not
  empty.

## What is not shown

* That the dimension is 3. It is a hypothesis here. `ThreeDimensions` and `TwoBits` (for example
  `TwoBits.bit_has_three_dimensions_of_pairs`) prove `n + 1 = 3` from their own hypotheses for a
  bit drawn as the unit ball in `n + 1` coordinates. Tying that count to `Module.finrank ℝ V` is
  not done here.
-/

namespace FromAxioms.BitChart

open Metric Set
open scoped RealInnerProductSpace

/-! ## Two facts about maps that can be undone -/

section Basics

variable {V E : Type*} [AddCommGroup V] [Module ℝ V]

/-- A map that can be undone sends a set onto the closed unit ball exactly when the set
consists of the points sent into that ball. -/
theorem image_eq_closedBall_iff [NormedAddCommGroup E] [NormedSpace ℝ E] (T : V ≃ᵃ[ℝ] E)
    (S : Set V) :
    T '' S = closedBall 0 1 ↔ ∀ s, s ∈ S ↔ ‖T s‖ ≤ 1 := by
  constructor
  · intro h s
    rw [← mem_closedBall_zero_iff, ← h]
    exact T.injective.mem_set_image.symm
  · intro h
    ext x
    rw [mem_closedBall_zero_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (h s).1 hs
    · intro hx
      exact ⟨T.symm x, (h _).2 (by rwa [T.apply_symm_apply]), T.apply_symm_apply x⟩

/-- The linear part of a chart that sends `c` to the origin: `T` of a point is the linear
part applied to the point minus `c`. -/
theorem linear_sub_center [AddCommGroup E] [Module ℝ E] (T : V ≃ᵃ[ℝ] E) {c : V} (hT0 : T c = 0)
    (v : V) :
    T.linear (v - c) = T v := by
  have h := T.toAffineMap.linearMap_vsub v c
  change T.linear (v - c) = T v - T c at h
  rw [hT0, sub_zero] at h
  exact h

end Basics

/-! ## The change of coordinates -/

section Chart

variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **A chart takes the ball to the unit ball.** Let `T` turn `B`, measured from the center
`c`, into `r ^ 2` times the dot product of `E`. Then `T` sends the set of points within
`B`-distance `r` of `c` onto the closed unit ball around the origin. -/
theorem image_ball_of_chart (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : V) {r : ℝ} (hr : 0 < r)
    (T : V ≃ᵃ[ℝ] E) (hTB : ∀ u v, B (u - c) (v - c) = r ^ 2 * ⟪T u, T v⟫) :
    T '' {s | B (s - c) (s - c) ≤ r ^ 2} = closedBall 0 1 := by
  rw [image_eq_closedBall_iff]
  intro s
  rw [mem_ofPred_eq, hTB, real_inner_self_eq_norm_sq, mul_le_iff_le_one_right (pow_pos hr 2),
    sq_le_one_iff₀ (norm_nonneg _)]

/-- **The chart.** Let `B` be a symmetric and positive dot product on a space `V` of dimension
`n`, let `c` be a point and `r > 0`. Then there is a straight-line map `T` from `V` onto the
ordinary space `ℝⁿ` that can be undone, with these properties. It sends `c` to the origin.
For all `u` and `v`, `B (u - c) (v - c)` is `r ^ 2` times the ordinary dot product of `T u`
and `T v`. And it sends the set of points within `B`-distance `r` of `c` onto the closed unit
ball. The map is `T s = r⁻¹ • L (s - c)`, where `L` is coordinates in which `B` is the
ordinary dot product (`Averaging.exists_coordinates`). -/
theorem exists_chart [FiniteDimensional ℝ V] {n : ℕ} (hn : Module.finrank ℝ V = n)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ u v, B u v = B v u)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) (c : V) {r : ℝ} (hr : 0 < r) :
    ∃ T : V ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n), T c = 0 ∧
      (∀ u v, B (u - c) (v - c) = r ^ 2 * ⟪T u, T v⟫) ∧
      T '' {s | B (s - c) (s - c) ≤ r ^ 2} = closedBall 0 1 := by
  subst hn
  obtain ⟨L, hL⟩ := Averaging.exists_coordinates B hsymm hpos
  let T : V ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    (AffineEquiv.vaddConst ℝ c).symm.trans
      (L.trans (LinearEquiv.smulOfNeZero ℝ _ r⁻¹ (inv_ne_zero hr.ne'))).toAffineEquiv
  have hT : ∀ s, T s = r⁻¹ • L (s - c) := fun s => rfl
  have hTB : ∀ u v, B (u - c) (v - c) = r ^ 2 * ⟪T u, T v⟫ := by
    intro u v
    rw [hT, hT, real_inner_smul_left, real_inner_smul_right, hL]
    field_simp
  refine ⟨T, ?_, hTB, image_ball_of_chart B c hr T hTB⟩
  rw [hT, sub_self, map_zero, smul_zero]

/-! ## Measurements in the chart -/

/-- **Measurements carry over.** Let `T` send the state space `S` onto the closed unit ball of
a space `E` of finite dimension. Let `f` be a straight-line rule on `V` whose values on `S` lie
between 0 and 1. Then there are a number `α` and a vector `w` of `E` such that
`Ball.IsMeasurement α w` holds, that is `0 ≤ α + ⟪w, x⟫ ≤ 1` for every `x` with `‖x‖ ≤ 1`,
and `f s = α + ⟪w, T s⟫` for every `s`. -/
theorem measurement_in_chart [FiniteDimensional ℝ E] (T : V ≃ᵃ[ℝ] E) (S : Set V)
    (hS : T '' S = closedBall 0 1) (f : V →ᵃ[ℝ] ℝ) (hf : ∀ s ∈ S, 0 ≤ f s ∧ f s ≤ 1) :
    ∃ (α : ℝ) (w : E), Ball.IsMeasurement α w ∧ ∀ s, f s = α + ⟪w, T s⟫ := by
  have hmem := (image_eq_closedBall_iff T S).1 hS
  have := FiniteDimensional.complete ℝ E
  let φ : E →ₗ[ℝ] ℝ := f.linear ∘ₗ (T.symm.linear : E →ₗ[ℝ] V)
  let w : E := (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap φ)
  have hw : ∀ x, ⟪w, x⟫ = φ x := fun x => by
    rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']
  have hf' : ∀ s, f s = f (T.symm 0) + ⟪w, T s⟫ := by
    intro s
    rw [hw]
    have h1 : T.symm.linear (T s) = s - T.symm 0 := by
      have h := T.symm.toAffineMap.linearMap_vsub (T s) 0
      change T.symm.linear (T s - 0) = T.symm (T s) - T.symm 0 at h
      rw [sub_zero, T.symm_apply_apply] at h
      exact h
    have h2 : f.linear (s - T.symm 0) = f s - f (T.symm 0) := f.linearMap_vsub s (T.symm 0)
    show f s = f (T.symm 0) + f.linear (T.symm.linear (T s))
    rw [h1, h2]
    ring
  refine ⟨f (T.symm 0), w, fun x hx => ?_, hf'⟩
  have h := hf (T.symm x) ((hmem _).2 (by rwa [T.apply_symm_apply]))
  rw [hf' (T.symm x), T.apply_symm_apply] at h
  exact h

/-- **And back.** Let `T` send the state space `S` onto the closed unit ball. For every `α` and
`w` with `Ball.IsMeasurement α w`, the rule `s ↦ α + ⟪w, T s⟫` is a straight-line rule on `V`
whose values on `S` lie between 0 and 1. -/
theorem measurement_of_chart (T : V ≃ᵃ[ℝ] E) (S : Set V) (hS : T '' S = closedBall 0 1)
    (α : ℝ) (w : E) (hm : Ball.IsMeasurement α w) :
    ∃ f : V →ᵃ[ℝ] ℝ, (∀ s ∈ S, 0 ≤ f s ∧ f s ≤ 1) ∧ ∀ s, f s = α + ⟪w, T s⟫ := by
  have hmem := (image_eq_closedBall_iff T S).1 hS
  let f : V →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ V α + (innerSL ℝ w).toLinearMap.toAffineMap.comp T.toAffineMap
  have hf : ∀ s, f s = α + ⟪w, T s⟫ := fun s => by simp [f]
  refine ⟨f, fun s hs => ?_, hf⟩
  rw [hf]
  exact hm (T s) ((hmem s).1 hs)

/-- **The trace rule in the chart.** Let `T` send the state space `S` onto the closed unit
ball of `ℝ³`. Let `f` be a straight-line rule with values between 0 and 1 on `S`, which says
yes for sure on the state `n` and no for sure on the state `s`. Then for every `t` the odds
`f t` equal the trace of the product of the two by two matrices `Qubit.ρ` built from the
coordinates of `n` and of `t`. -/
theorem trace_rule_in_chart (T : V ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)) (S : Set V)
    (hS : T '' S = closedBall 0 1) (f : V →ᵃ[ℝ] ℝ) (hf : ∀ s ∈ S, 0 ≤ f s ∧ f s ≤ 1)
    {n s : V} (hn : n ∈ S) (hs : s ∈ S) (yes : f n = 1) (no : f s = 0) (t : V) :
    (Qubit.ρ (T n 0) (T n 1) (T n 2) * Qubit.ρ (T t 0) (T t 1) (T t 2)).trace = (f t : ℂ) := by
  have hmem := (image_eq_closedBall_iff T S).1 hS
  obtain ⟨α, w, hm, hfw⟩ := measurement_in_chart T S hS f hf
  rw [hfw] at yes no
  rw [hfw]
  exact Connections.trace_of_separating_measurement (T n) (T s) w α ((hmem n).1 hn)
    ((hmem s).1 hs) hm yes no (T t)

end Chart

/-! ## Symmetries in the chart -/

section Symmetry

variable {G V E : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Symmetries become rotations.** Let no symmetry change the dot product `B` and none move
the center `c`. Let `T` send `c` to the origin and turn `B`, measured from `c`, into `r ^ 2`
times the dot product of `E`, with `r ≠ 0`. Then each symmetry `g`, written in the coordinates
`T`, is a linear map `U` of `E` that can be undone and keeps all lengths: `T (ρ g v) = U (T v)`
for every `v`. Such a map is a rotation, possibly with a mirror flip. -/
theorem symmetry_is_isometry (ρ : G →* (V →L[ℝ] V)) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hinv : ∀ g u v, B (ρ g u) (ρ g v) = B u v) {c : V} (hc : ∀ g, ρ g c = c) {r : ℝ}
    (hr : r ≠ 0) (T : V ≃ᵃ[ℝ] E) (hT0 : T c = 0)
    (hTB : ∀ u v, B (u - c) (v - c) = r ^ 2 * ⟪T u, T v⟫) (g : G) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ v, T (ρ g v) = U (T v) := by
  have hlin := linear_sub_center T hT0
  have undo : ∀ h : G, ∀ v, ρ h (ρ h⁻¹ v) = v := fun h v => by
    show (ρ h * ρ h⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have undo' : ∀ h : G, ∀ v, ρ h⁻¹ (ρ h v) = v := fun h v => by
    simpa using undo h⁻¹ v
  let A : V ≃ₗ[ℝ] V :=
    { toFun := ρ g
      invFun := ρ g⁻¹
      map_add' := map_add (ρ g)
      map_smul' := map_smul (ρ g)
      left_inv := undo' g
      right_inv := undo g }
  let U0 : E ≃ₗ[ℝ] E := T.linear.symm.trans (A.trans T.linear)
  have key : ∀ a b, r ^ 2 * ⟪T.linear a, T.linear b⟫ = B a b := by
    intro a b
    have h := hTB (a + c) (b + c)
    rw [← hlin (a + c), ← hlin (b + c), add_sub_cancel_right, add_sub_cancel_right] at h
    exact h.symm
  have hinner : ∀ x y, ⟪U0 x, U0 y⟫ = ⟪x, y⟫ := by
    intro x y
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    show r ^ 2 * ⟪T.linear (ρ g (T.linear.symm x)), T.linear (ρ g (T.linear.symm y))⟫ =
      r ^ 2 * ⟪x, y⟫
    rw [key, hinv, ← key, T.linear.apply_symm_apply, T.linear.apply_symm_apply]
  refine ⟨U0.isometryOfInner hinner, fun v => ?_⟩
  show T (ρ g v) = T.linear (ρ g (T.linear.symm (T v)))
  rw [← hlin (ρ g v), ← hlin v, T.linear.symm_apply_apply, map_sub (ρ g) v c, hc]

end Symmetry

/-! ## The bit is the Bloch ball -/

/-- **The bit is the Bloch ball.** Take the hypotheses of
`BitAxioms.bit_is_a_ball_from_axioms`, and suppose the space of the bit has dimension 3.
Then besides the dot product `B`, the center `c` and the radius `r > 0` given there, there is
a straight-line map `T` from `V` onto `ℝ³` that can be undone, such that:

* `T` sends `c` to the origin and turns `B`, measured from `c`, into `r ^ 2` times the ordinary
  dot product, so it sends the state space onto the closed unit ball;
* every symmetry, written in the coordinates `T`, is a linear map that keeps all lengths;
* the straight-line rules with values between 0 and 1 on the states are exactly the rules
  `s ↦ α + ⟪w, T s⟫` with `Ball.IsMeasurement α w`;
* if such a rule `f` says yes for sure on a state `n` and no for sure on a state `s`, then for
  every `t` its odds `f t` are given by the trace rule for the two by two matrices `Qubit.ρ`
  built from the coordinates of `n` and `t`. -/
theorem bit_is_the_bloch_ball {G V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v)
    (S : Set V) (hcomp : IsCompact S) (hconv : Convex ℝ S) (hint : (interior S).Nonempty)
    (hS : ∀ g, ρ g '' S ⊆ S)
    (htrans : ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ, ∃ g, ρ g a = b)
    (hA : BitAxioms.SureYesIsUnique S) (hdim : Module.finrank ℝ V = 3) :
    ∃ (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : V) (r : ℝ) (T : V ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)),
      0 < r ∧ (∀ u v, B u v = B v u) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      (∀ g u v, B (ρ g u) (ρ g v) = B u v) ∧ (∀ g, ρ g c = c) ∧
      S = {s | B (s - c) (s - c) ≤ r ^ 2} ∧
      T c = 0 ∧ (∀ u v, B (u - c) (v - c) = r ^ 2 * ⟪T u, T v⟫) ∧
      T '' S = closedBall 0 1 ∧
      (∀ g, ∃ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        ∀ v, T (ρ g v) = U (T v)) ∧
      (∀ f : V →ᵃ[ℝ] ℝ, (∀ s ∈ S, 0 ≤ f s ∧ f s ≤ 1) →
        ∃ (α : ℝ) (w : EuclideanSpace ℝ (Fin 3)), Ball.IsMeasurement α w ∧
          ∀ s, f s = α + ⟪w, T s⟫) ∧
      (∀ (α : ℝ) (w : EuclideanSpace ℝ (Fin 3)), Ball.IsMeasurement α w →
        ∃ f : V →ᵃ[ℝ] ℝ, (∀ s ∈ S, 0 ≤ f s ∧ f s ≤ 1) ∧ ∀ s, f s = α + ⟪w, T s⟫) ∧
      ∀ f : V →ᵃ[ℝ] ℝ, (∀ s ∈ S, 0 ≤ f s ∧ f s ≤ 1) →
        ∀ n ∈ S, ∀ s ∈ S, f n = 1 → f s = 0 → ∀ t,
          (Qubit.ρ (T n 0) (T n 1) (T n 2) * Qubit.ρ (T t 0) (T t 1) (T t 2)).trace =
            (f t : ℂ) := by
  obtain ⟨B, c, r, hr, hsymm, hpos, hinv, hc, hSeq⟩ :=
    BitAxioms.bit_is_a_ball_from_axioms ρ hcont S hcomp hconv hint hS htrans hA
  obtain ⟨T, hT0, hTB, hball⟩ := exists_chart hdim B hsymm hpos c hr
  rw [← hSeq] at hball
  exact ⟨B, c, r, T, hr, hsymm, hpos, hinv, hc, hSeq, hT0, hTB, hball,
    symmetry_is_isometry ρ B hinv hc hr.ne' T hT0 hTB,
    measurement_in_chart T S hball, measurement_of_chart T S hball,
    fun f hf n hn s hs yes no t => trace_rule_in_chart T S hball f hf hn hs yes no t⟩

/-! ## The hypotheses can hold together -/

section Witness

/-- The ordinary space `ℝ³`. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Taking the adjoint of a linear map of `ℝ³` is continuous. Mathlib proves this for every
normed star group; here the instance is given directly, since the two routes to the topology
on linear maps are not matched by instance search. -/
instance adjoint_continuousStar : ContinuousStar (E3 →L[ℝ] E3) :=
  ⟨show Continuous fun A : E3 →L[ℝ] E3 => ContinuousLinearMap.adjoint A from
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E3) (F := E3)).continuous⟩

/-- The group of all linear maps of `ℝ³` that keep lengths, as the unitary elements of the
algebra of linear maps, is compact: it is closed, and it lies in the ball of maps of size at
most 1. -/
instance isometries_compactSpace : CompactSpace (unitary (E3 →L[ℝ] E3)) := by
  have hK : IsCompact (unitary (E3 →L[ℝ] E3) : Set (E3 →L[ℝ] E3)) := ?_
  · exact isCompact_iff_compactSpace.mp hK
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitary
    ((Metric.isBounded_closedBall (x := (0 : E3 →L[ℝ] E3)) (r := 1)).subset ?_)
  intro u hu
  rw [mem_closedBall_zero_iff]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact (Unitary.norm_map ⟨u, hu⟩ x).le

/-- **The hypotheses can hold together.** The closed unit ball in `ℝ³`, acted on by the group
of all linear maps that keep lengths, meets every hypothesis of `bit_is_the_bloch_ball`. The
group is compact. Any unit vector can be carried to any other by a mirror flip, so the
symmetries can turn any pure state into any other. -/
theorem isometries_satisfy_hypotheses :
    (∀ v : E3, Continuous fun g : unitary (E3 →L[ℝ] E3) => (unitary _).subtype g v) ∧
    IsCompact (closedBall (0 : E3) 1) ∧ Convex ℝ (closedBall (0 : E3) 1) ∧
    (interior (closedBall (0 : E3) 1)).Nonempty ∧
    (∀ g, (unitary (E3 →L[ℝ] E3)).subtype g '' closedBall 0 1 ⊆ closedBall 0 1) ∧
    (∀ a ∈ (closedBall (0 : E3) 1).extremePoints ℝ,
      ∀ b ∈ (closedBall (0 : E3) 1).extremePoints ℝ,
        ∃ g, (unitary (E3 →L[ℝ] E3)).subtype g a = b) ∧
    BitAxioms.SureYesIsUnique (closedBall (0 : E3) 1) ∧
    Module.finrank ℝ E3 = 3 := by
  refine ⟨fun v => continuous_subtype_val.clm_apply continuous_const,
    isCompact_closedBall _ _, convex_closedBall _ _, ⟨0, ?_⟩, ?_, ?_,
    BitAxioms.sureYesIsUnique_of_no_two_best_states _
      fun f hf x hx y hy hxm hym => Ball.closedBall_faces_are_points f hf x hx y hy hxm hym,
    finrank_euclideanSpace_fin⟩
  · rw [interior_closedBall _ one_ne_zero]
    exact mem_ball_self one_pos
  · rintro g _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [Submonoid.coe_subtype, Unitary.norm_map g x]
    exact hx
  · intro a ha b hb
    have hab : ‖a‖ = ‖b‖ := by
      rw [mem_sphere_zero_iff_norm.1 (StrictConvexSpace.extremePoints_closedBall_eq_sphere.subset
        ha), mem_sphere_zero_iff_norm.1
        (StrictConvexSpace.extremePoints_closedBall_eq_sphere.subset hb)]
    refine ⟨Unitary.linearIsometryEquiv.symm (Submodule.reflection (ℝ ∙ (a - b))ᗮ), ?_⟩
    rw [Submonoid.coe_subtype, Unitary.coe_symm_linearIsometryEquiv_apply]
    exact Submodule.reflection_sub hab

/-- **The theorem applied to the example.** For the closed unit ball in `ℝ³` with the group of
all linear maps that keep lengths, `bit_is_the_bloch_ball` gives a chart `T` that sends the
ball onto itself, in which every symmetry keeps lengths. This is a check that the theorem can
be used. -/
theorem bloch_ball_example :
    ∃ T : E3 ≃ᵃ[ℝ] E3, T '' closedBall 0 1 = closedBall 0 1 ∧
      ∀ g : unitary (E3 →L[ℝ] E3), ∃ U : E3 ≃ₗᵢ[ℝ] E3,
        ∀ v, T ((unitary (E3 →L[ℝ] E3)).subtype g v) = U (T v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := isometries_satisfy_hypotheses
  obtain ⟨_, _, _, T, -, -, -, -, -, -, -, -, hball, hrot, -⟩ :=
    bit_is_the_bloch_ball (unitary (E3 →L[ℝ] E3)).subtype h1 _ h2 h3 h4 h5 h6 h7 h8
  exact ⟨T, hball, hrot⟩

end Witness

end FromAxioms.BitChart
