import FromAxioms.BitChart
import FromAxioms.Turns

/-!
# The bit is the Bloch ball, with the dimension taken from pairs of bits

`BitChart.bit_is_the_bloch_ball` describes a bit in the coordinates of the Bloch ball, but it
assumes that the space `V` where the bit lives has dimension 3. `Turns.bit_has_three_dimensions`
proves a count of three for a bit drawn as a ball in the coordinates `Coord n`, which are
`n + 1` numbers, from pure-state reachability for the bit, locality, exact bit tests for product measurements, the subspace conditions for the pair,
the count `K` of numbers that fix a state, and the pole theorem proved in
`SphereRecovery.turns_from_transitivity`. This file joins the two.

## What joins them, and what does not

The only link assumed between the bit in `V` and the bit in the pair's coordinates is that
they have the same number of dimensions: `Module.finrank ℝ V = n + 1` (`hn`). Nothing here says
that the ball in `Coord n`, its group `𝒢` or the pair states `𝒮` are the bit in `V`, its
symmetries and its pairs, written in other coordinates. Carrying the bit in `V` itself into the
pair's coordinates is a separate bridge, not made here.

## Main results

* `bit_is_the_bloch_ball_of_pairs`: the conclusion of `BitChart.bit_is_the_bloch_ball`, with
  its dimension hypothesis replaced by the hypotheses of `Turns.bit_has_three_dimensions` and
  `hn`.
* `unit_ball_and_qubit_pairs_meet_hypotheses`: the closed unit ball in `ℝ³` with the group of
  all linear maps that keep lengths, together with the shared bit of two qubits, meets every
  hypothesis about these systems.
* `bloch_ball_of_pairs_example`: the main theorem applied to that example, using the pole
  theorem.
-/

namespace FromAxioms.QubitFromPairs

open Metric Set Matrix ThreeDimensions
open scoped RealInnerProductSpace

/-- **The bit is the Bloch ball, with its dimension found from pairs of bits.**

The bit lives in a space `V` of finite dimension with a dot product. Its state space `S` and
its group of symmetries `G` meet the hypotheses of `BitChart.bit_is_the_bloch_ball`: `G` is a
compact group acting on `V` by continuous linear maps, `S` is compact, convex and has interior
points, every symmetry maps `S` into itself, any pure state (extreme point of `S`) can be carried
to any other by a symmetry, and any test that is sure to say no on some state is sure to say yes
on at most one state (`BitAxioms.SureYesIsUnique`). That theorem also assumes that `V` has
dimension 3.
Here that assumption is replaced by the following.

* For some `n`, a pair state set `𝒮` and a group `𝒢` of `(n + 1) × (n + 1)` matrices, all the
  hypotheses of `Turns.bit_has_three_dimensions` hold: the pole theorem `hTT`; pure-state reachability for
  the bit drawn as the unit ball in `n + 1` coordinates (`hG`); locality for changes that keep
  the pole (`hloc`); exact bit tests for product measurements on the pair (`hprod`); the subspace conditions for the pair
  (`hSubspace`); and a count `K` that multiplies over pairs, grows, and gives `n + 2` numbers for a
  bit.
* `hn`: the space `V` has dimension `n + 1`, the same as that ball.

From the first group of hypotheses `Turns.bit_has_three_dimensions` gives `n + 1 = 3`, so `V`
has dimension 3 and `BitChart.bit_is_the_bloch_ball` applies. The conclusion is exactly its
conclusion: a dot product `B`, a center `c` and a radius `r > 0` that describe `S` as a ball,
and a chart `T` onto `ℝ³` that sends `S` onto the unit ball, makes every symmetry keep lengths,
matches the measurements with those of the Bloch ball, and gives the trace rule: if a test is
sure to say yes on `p` and sure to say no on some state, then its probability on any `t` is the
trace of the product of the two by two density matrices of `p` and `t`.

The only link between `V` and the pair's coordinates is the dimension `hn`. The theorem does
not say that `𝒢` and `𝒮` come from the group `G` and the states `S` of this bit. -/
theorem bit_is_the_bloch_ball_of_pairs {G V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v)
    (S : Set V) (hcomp : IsCompact S) (hconv : Convex ℝ S) (hint : (interior S).Nonempty)
    (hS : ∀ g, ρ g '' S ⊆ S)
    (htrans : ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ, ∃ g, ρ g a = b)
    (hA : BitAxioms.SureYesIsUnique S) {n : ℕ}
    (hTT : Turns.TurnsFromTransitivity) (𝒮 : Set (Pair n))
    (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) (hG : Turns.BitGroup 𝒢)
    (hloc : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A *ᵥ pole n = pole n → B *ᵥ pole n = pole n →
      ∀ ω ∈ 𝒮, Turns.localPair A B ω ∈ 𝒮)
    (hprod : ∀ ω ∈ 𝒮, ∀ e f : TwoBits.Rule n, TwoBits.IsMeasurement e →
      TwoBits.IsMeasurement f → 0 ≤ TwoBits.odds ω e f)
    (hSubspace : TwoBits.SharedIsBit 𝒮) (K : ℕ → ℕ)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b) (hK : K 2 = n + 1 + 1)
    (hn : Module.finrank ℝ V = n + 1) :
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
        ∀ p ∈ S, ∀ s ∈ S, f p = 1 → f s = 0 → ∀ t,
          (Qubit.ρ (T p 0) (T p 1) (T p 2) * Qubit.ρ (T t 0) (T t 1) (T t 2)).trace =
            (f t : ℂ) := by
  have h3 : n + 1 = 3 :=
    Turns.bit_has_three_dimensions hTT 𝒮 𝒢 hG hloc hprod hSubspace K hmul hmono hK
  exact BitChart.bit_is_the_bloch_ball ρ hcont S hcomp hconv hint hS htrans hA (hn.trans h3)

/-! ## The hypotheses can hold together -/

/-- The ordinary space `ℝ³`. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- **The system hypotheses can hold together.** Take the closed unit ball
in `ℝ³` as the state space, acted on by the group of all linear maps of `ℝ³` that keep lengths
(as in `BitChart.isometries_satisfy_hypotheses`). For the pair, take `n = 2`, the rotations of a
ball of three dimensions as the group `𝒢`, the shared bit of two qubits
(`ThreeDimensions.qubitShared`) as the pair states, and the complex count `K N = N ^ 2` (as in
`Turns.qubit_meets_transitive_hypotheses`). This checks every hypothesis about the
systems, including the equality of dimensions. `SphereRecovery.turns_from_transitivity`
supplies the general pole theorem `hTT`. -/
theorem unit_ball_and_qubit_pairs_meet_hypotheses :
    (∀ v : E3, Continuous fun g : unitary (E3 →L[ℝ] E3) => (unitary _).subtype g v) ∧
    IsCompact (closedBall (0 : E3) 1) ∧ Convex ℝ (closedBall (0 : E3) 1) ∧
    (interior (closedBall (0 : E3) 1)).Nonempty ∧
    (∀ g, (unitary (E3 →L[ℝ] E3)).subtype g '' closedBall 0 1 ⊆ closedBall 0 1) ∧
    (∀ a ∈ (closedBall (0 : E3) 1).extremePoints ℝ,
      ∀ b ∈ (closedBall (0 : E3) 1).extremePoints ℝ,
        ∃ g, (unitary (E3 →L[ℝ] E3)).subtype g a = b) ∧
    BitAxioms.SureYesIsUnique (closedBall (0 : E3) 1) ∧
    Turns.BitGroup Turns.rotationsThree ∧
    (∀ A ∈ Turns.rotationsThree, ∀ B ∈ Turns.rotationsThree, A *ᵥ pole 2 = pole 2 →
      B *ᵥ pole 2 = pole 2 → ∀ ω ∈ qubitShared, Turns.localPair A B ω ∈ qubitShared) ∧
    (∀ ω ∈ qubitShared, ∀ e f : TwoBits.Rule 2, TwoBits.IsMeasurement e →
      TwoBits.IsMeasurement f → 0 ≤ TwoBits.odds ω e f) ∧
    TwoBits.SharedIsBit qubitShared ∧
    Counting.CountMultiplies Counting.Kcomplex ∧ Counting.CountIncreases Counting.Kcomplex ∧
    Counting.Kcomplex 2 = 2 + 1 + 1 ∧
    Module.finrank ℝ E3 = 2 + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := BitChart.isometries_satisfy_hypotheses
  obtain ⟨q1, q2, -, -, q5, q6, q7⟩ := Turns.qubit_meets_transitive_hypotheses
  exact ⟨h1, h2, h3, h4, h5, h6, h7, q1, q2,
    TwoBits.qubitShared_satisfies_link_hypotheses.1, TwoBits.qubitShared_sharedIsBit,
    q5, q6, q7, h8⟩

/-- **The main theorem applied to the example.** Given the pole theorem `hTT`, the
hypotheses of `unit_ball_and_qubit_pairs_meet_hypotheses` feed
`bit_is_the_bloch_ball_of_pairs`, which gives a chart `T` of `ℝ³` that sends the closed unit
ball onto itself and in which every length keeping map stays length keeping. Here `hTT` is
supplied by `SphereRecovery.turns_from_transitivity`. -/
theorem bloch_ball_of_pairs_example (hTT : Turns.TurnsFromTransitivity) :
    ∃ T : E3 ≃ᵃ[ℝ] E3, T '' closedBall 0 1 = closedBall 0 1 ∧
      ∀ g : unitary (E3 →L[ℝ] E3), ∃ U : E3 ≃ₗᵢ[ℝ] E3,
        ∀ v, T ((unitary (E3 →L[ℝ] E3)).subtype g v) = U (T v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, q1, q2, q3, q4, q5, q6, q7, hn⟩ :=
    unit_ball_and_qubit_pairs_meet_hypotheses
  obtain ⟨_, _, _, T, -, -, -, -, -, -, -, -, hball, hrot, -⟩ :=
    bit_is_the_bloch_ball_of_pairs (unitary (E3 →L[ℝ] E3)).subtype h1 _ h2 h3 h4 h5 h6 h7
      hTT qubitShared Turns.rotationsThree q1 q2 q3 q4 Counting.Kcomplex q5 q6 q7 hn
  exact ⟨T, hball, hrot⟩

end FromAxioms.QubitFromPairs
