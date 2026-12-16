import FromAxioms.TwoBits
import FromAxioms.BitChart

/-!
# the subspace conditions for the pair, with the bit taken from the axioms

`TwoBits.SharedIsBit 𝒮` says that the states of a pair that never read `01` or `10` are an
injective straight-line image of the unit ball. That is the subspace conditions for the pair with the conclusion of
Step 2 (a bit is a ball) already put in. the subspace conditions itself says less: those states form a bit, that is,
a state set that meets the bit axioms. This file starts from that weaker reading.

`sharedIsBit_of_axioms` assumes that the shared states are an injective straight-line copy of
some state set `X` that meets the hypotheses of Step 2 (`BitAxioms.bit_is_a_ball_from_axioms`):
`X` is compact and convex with an inside, a compact group of symmetries carries any pure state
to any other, and no measurement has two different sure-yes states. Step 2 makes `X` an
ellipsoid, `BitChart.exists_chart` turns the ellipsoid into the unit ball, and a change of
coordinates that keeps the dot product lands in the coordinates of `TwoBits`. The conclusion is
`SharedIsBit 𝒮`. That the shared bit has the same dimension `n + 1` as each of the two bits is
assumed here, not derived: `X` lives in a space `V` with `finrank V = n + 1`.

`link_needs_three_of_axioms` is `TwoBits.link_needs_three` with its assumption `hSubspace` replaced
in this way. `qubitPairs_meets_shared_ball_hypotheses` checks that all states of two qubits,
with the Bloch ball and the group of all length-keeping maps of `ℝ³`, meet every hypothesis.

`hypotheses_of_sharedIsBit` goes the other way: `SharedIsBit 𝒮` gives all the hypotheses, with
`X` the closed unit ball of the ordinary space of dimension `n + 1` and the group of all linear
maps that keep lengths. So the new hypotheses are no stronger than `SharedIsBit 𝒮`, and with
`sharedIsBit_of_axioms` the two say the same.
-/

namespace FromAxioms.SharedBall

open Metric Set Matrix FromAxioms.ThreeDimensions FromAxioms.TwoBits

noncomputable section

variable {n : ℕ}

/-! ## Ordinary coordinates and ball coordinates -/

/-- Some way to list the `n + 1` coordinates of a ball, the pole first or not. Any listing
works, since only the image of the unit ball matters. -/
def coordEquiv (n : ℕ) : Coord n ≃ Fin (n + 1) :=
  Fintype.equivOfCardEq (by simp [add_comm])

/-- The ordinary space of dimension `n + 1`, written in the coordinates `Coord n` of a ball.
The map only relists the coordinates. -/
def ballCoords (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] (Coord n → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).trans (LinearEquiv.funCongrLeft ℝ ℝ (coordEquiv n))

/-- Relisting the coordinates keeps the dot product: the dot product of a point with itself in
ball coordinates is its squared length. -/
theorem ballCoords_dotProduct (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ballCoords n x ⬝ᵥ ballCoords n x = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, ballCoords, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
    star_trivial]
  exact Equiv.sum_comp (coordEquiv n) (fun j => x.ofLp j * x.ofLp j)

/-- Relisting the coordinates carries the closed unit ball onto `TwoBits.unitBall`. -/
theorem ballCoords_closedBall : ballCoords n '' closedBall 0 1 = unitBall n := by
  ext y
  rw [LinearEquiv.image_eq_preimage_symm, mem_preimage, mem_closedBall_zero_iff, unitBall,
    mem_ofPred_eq, ← (ballCoords n).apply_symm_apply y, LinearEquiv.symm_apply_apply,
    ballCoords_dotProduct, sq_le_one_iff₀ (norm_nonneg _)]

/-! ## the subspace conditions for the pair, read with the bit axioms -/

/-- **The shared bit is a ball, from the bit axioms.** Let `V` be a real inner product space of
dimension `n + 1` and `X` a set of states in it. That the shared bit has the same dimension
`n + 1` as each of the two bits is assumed here, not derived. Suppose `X` meets the hypotheses
of Step 2: it is compact and convex with an inside; a compact group acts on `V` by linear maps
that depend continuously on the group element and carry `X` into itself; any extreme point of
`X` can be carried to any other; and every straight-line rule with values between 0 and 1 on
`X` that says no for sure somewhere says yes for sure at one state at most. Suppose also that
an injective straight-line map `φ` carries `X` onto the states of the pair that never read `01`
or `10`. This is the subspace conditions for the pair: those states form a bit. Then they are an injective
straight-line image of the unit ball, which is `TwoBits.SharedIsBit 𝒮`. -/
theorem sharedIsBit_of_axioms {G V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1)
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v)
    (X : Set V) (hcomp : IsCompact X) (hconv : Convex ℝ X) (hint : (interior X).Nonempty)
    (hX : ∀ g, ρ g '' X ⊆ X)
    (htrans : ∀ a ∈ X.extremePoints ℝ, ∀ b ∈ X.extremePoints ℝ, ∃ g, ρ g a = b)
    (hA : BitAxioms.SureYesIsUnique X)
    (𝒮 : Set (Pair n)) (φ : V →ᵃ[ℝ] Pair n) (hφ : Function.Injective φ)
    (hφX : φ '' X = sharedBit 𝒮) :
    SharedIsBit 𝒮 := by
  obtain ⟨B, c, r, hr, hsymm, hpos, -, -, hXeq⟩ :=
    BitAxioms.bit_is_a_ball_from_axioms ρ hcont X hcomp hconv hint hX htrans hA
  obtain ⟨T, -, -, hball⟩ := BitChart.exists_chart hdim B hsymm hpos c hr
  rw [← hXeq] at hball
  have h1 : (ballCoords n).symm '' unitBall n = closedBall 0 1 := by
    rw [← ballCoords_closedBall, ← image_comp]
    simp
  have h2 : T.symm '' closedBall 0 1 = X := by
    rw [← hball, ← image_comp]
    simp
  refine ⟨φ.comp (T.symm.toAffineMap.comp (ballCoords n).symm.toLinearMap.toAffineMap),
    ?_, ?_⟩
  · exact hφ.comp (T.symm.injective.comp (ballCoords n).symm.injective)
  · rw [AffineMap.coe_comp, AffineMap.coe_comp, image_comp, image_comp]
    simp only [LinearMap.coe_toAffineMap, LinearEquiv.coe_coe, AffineEquiv.coe_toAffineMap]
    rw [h1, h2, hφX]

/-- **Two bits that share a bit live in at most three dimensions, with the shared bit read
from the bit axioms.** This is `TwoBits.link_needs_three` with its assumption `hSubspace` replaced
by the hypotheses of `sharedIsBit_of_axioms`: the states of the pair that never read `01` or
`10` are an injective straight-line copy `φ '' X` of a state set `X` that meets the hypotheses
of Step 2. That the shared bit has the same dimension `n + 1` as each of the two bits is
assumed here, not derived (`hdim`). `hprod` is as in `link_needs_three`: every state of the
pair gives nonnegative odds to "yes and yes" for every pair of measurements, one on each bit.
Here `hL` allows all independent pole rotations. The argument in
`SphereRecovery.shared_bit_bound` also covers the exceptional pole group. -/
theorem link_needs_three_of_axioms {G V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1)
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v)
    (X : Set V) (hcomp : IsCompact X) (hconv : Convex ℝ X) (hint : (interior X).Nonempty)
    (hX : ∀ g, ρ g '' X ⊆ X)
    (htrans : ∀ a ∈ X.extremePoints ℝ, ∀ b ∈ X.extremePoints ℝ, ∃ g, ρ g a = b)
    (hA : BitAxioms.SureYesIsUnique X)
    (𝒮 : Set (Pair n)) (φ : V →ᵃ[ℝ] Pair n) (hφ : Function.Injective φ)
    (hφX : φ '' X = sharedBit 𝒮)
    (hprod : ∀ ω ∈ 𝒮, ∀ e f : Rule n, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f)
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮) :
    n + 1 ≤ 3 :=
  link_needs_three 𝒮 hprod hL
    (sharedIsBit_of_axioms hdim ρ hcont X hcomp hconv hint hX htrans hA 𝒮 φ hφ hφX)

/-! ## The converse: `SharedIsBit` gives the hypotheses -/

section Converse

/-- The ordinary space of dimension `n + 1`. -/
local notation "En" => EuclideanSpace ℝ (Fin (n + 1))

/-- Taking the adjoint of a linear map of the ordinary space is continuous. Mathlib proves this
for every normed star group; here the instance is given directly, as in `BitChart`, since the
two routes to the topology on linear maps are not matched by instance search. -/
instance adjoint_continuousStar : ContinuousStar (En →L[ℝ] En) :=
  ⟨show Continuous fun A : En →L[ℝ] En => ContinuousLinearMap.adjoint A from
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := En) (F := En)).continuous⟩

/-- The group of all linear maps of the ordinary space that keep lengths is compact: it is
closed, and it lies in the ball of maps of size at most 1. -/
instance isometries_compactSpace : CompactSpace (unitary (En →L[ℝ] En)) := by
  have hK : IsCompact (unitary (En →L[ℝ] En) : Set (En →L[ℝ] En)) := ?_
  · exact isCompact_iff_compactSpace.mp hK
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitary
    ((Metric.isBounded_closedBall (x := (0 : En →L[ℝ] En)) (r := 1)).subset ?_)
  intro u hu
  rw [mem_closedBall_zero_iff]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact (Unitary.norm_map ⟨u, hu⟩ x).le

/-- **`SharedIsBit` gives the hypotheses back.** Suppose `TwoBits.SharedIsBit 𝒮`: the states
of the pair that never read `01` or `10` are an injective straight-line image of the unit ball.
Take `V` the ordinary space of dimension `n + 1`, `X` its closed unit ball, and the group of
all linear maps of `V` that keep lengths (a compact group, by the instance above). Then every
hypothesis of `sharedIsBit_of_axioms` holds, with `φ` the given map after a relisting of
coordinates. So those hypotheses ask for no more than `SharedIsBit 𝒮`. -/
theorem hypotheses_of_sharedIsBit {𝒮 : Set (Pair n)} (h : SharedIsBit 𝒮) :
    (∀ v : En, Continuous fun g : unitary (En →L[ℝ] En) => (unitary _).subtype g v) ∧
    IsCompact (closedBall (0 : En) 1) ∧ Convex ℝ (closedBall (0 : En) 1) ∧
    (interior (closedBall (0 : En) 1)).Nonempty ∧
    (∀ g, (unitary (En →L[ℝ] En)).subtype g '' closedBall 0 1 ⊆ closedBall 0 1) ∧
    (∀ a ∈ (closedBall (0 : En) 1).extremePoints ℝ,
      ∀ b ∈ (closedBall (0 : En) 1).extremePoints ℝ,
        ∃ g, (unitary (En →L[ℝ] En)).subtype g a = b) ∧
    BitAxioms.SureYesIsUnique (closedBall (0 : En) 1) ∧
    Module.finrank ℝ En = n + 1 ∧
    ∃ φ : En →ᵃ[ℝ] Pair n, Function.Injective φ ∧ φ '' closedBall 0 1 = sharedBit 𝒮 := by
  obtain ⟨f, hf, himg⟩ := h
  refine ⟨fun v => continuous_subtype_val.clm_apply continuous_const,
    isCompact_closedBall _ _, convex_closedBall _ _, ⟨0, ?_⟩, ?_, ?_,
    BitAxioms.sureYesIsUnique_of_no_two_best_states _
      fun f hf x hx y hy hxm hym => Ball.closedBall_faces_are_points f hf x hx y hy hxm hym,
    finrank_euclideanSpace_fin, f.comp (ballCoords n).toLinearMap.toAffineMap,
    hf.comp (ballCoords n).injective, ?_⟩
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
  · rw [AffineMap.coe_comp, image_comp]
    simp only [LinearMap.coe_toAffineMap, LinearEquiv.coe_coe]
    rw [ballCoords_closedBall, himg]

end Converse

/-! ## The hypotheses can hold together -/

/-- The ordinary space `ℝ³`. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The map that places the Bloch ball on the shared bit of two qubits: relist the coordinates,
then apply `TwoBits.sharedPlace`. -/
def blochShared : E3 →ᵃ[ℝ] Pair 2 :=
  sharedPlace.comp (ballCoords 2).toLinearMap.toAffineMap

/-- **All states of two qubits meet the hypotheses.** Take `V = ℝ³`, the closed unit ball as
`X`, and the group of all linear maps of `ℝ³` that keep lengths. They meet the hypotheses of
Step 2 (`BitChart.isometries_satisfy_hypotheses`), and `ℝ³` has dimension `2 + 1`. The map
`blochShared` is injective and carries the ball onto the states of two qubits that never read
`01` or `10`. The states of two qubits also give nonnegative odds to every pair of
measurements and are carried into themselves by every pair of turns about the poles. So no
hypothesis of `link_needs_three_of_axioms` is empty. -/
theorem qubitPairs_meets_shared_ball_hypotheses :
    (∀ v : E3, Continuous fun g : unitary (E3 →L[ℝ] E3) => (unitary _).subtype g v) ∧
    IsCompact (closedBall (0 : E3) 1) ∧ Convex ℝ (closedBall (0 : E3) 1) ∧
    (interior (closedBall (0 : E3) 1)).Nonempty ∧
    (∀ g, (unitary (E3 →L[ℝ] E3)).subtype g '' closedBall 0 1 ⊆ closedBall 0 1) ∧
    (∀ a ∈ (closedBall (0 : E3) 1).extremePoints ℝ,
      ∀ b ∈ (closedBall (0 : E3) 1).extremePoints ℝ,
        ∃ g, (unitary (E3 →L[ℝ] E3)).subtype g a = b) ∧
    BitAxioms.SureYesIsUnique (closedBall (0 : E3) 1) ∧
    Module.finrank ℝ E3 = 2 + 1 ∧
    Function.Injective blochShared ∧ blochShared '' closedBall 0 1 = sharedBit qubitPairs ∧
    (∀ ω ∈ qubitPairs, ∀ e f : Rule 2, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f) ∧
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ ω ∈ qubitPairs,
        turn R S ω ∈ qubitPairs) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := BitChart.isometries_satisfy_hypotheses
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, qubitPairs_products, qubitPairs_turn⟩
  · exact sharedPlace_injective.comp (ballCoords 2).injective
  · rw [blochShared, AffineMap.coe_comp, image_comp]
    simp only [LinearMap.coe_toAffineMap, LinearEquiv.coe_coe]
    rw [ballCoords_closedBall, sharedPlace_unitBall, sharedBit_qubitPairs]

/-- `link_needs_three_of_axioms` applied to all states of two qubits. Its conclusion
`2 + 1 ≤ 3` holds with equality, so the hypotheses can hold together and the bound cannot be
lowered. -/
theorem qubitPairs_link_needs_three_of_axioms : 2 + 1 ≤ 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    qubitPairs_meets_shared_ball_hypotheses
  exact link_needs_three_of_axioms h8 (unitary (E3 →L[ℝ] E3)).subtype h1 _ h2 h3 h4 h5 h6 h7
    qubitPairs blochShared h9 h10 h11 h12

end

end FromAxioms.SharedBall
