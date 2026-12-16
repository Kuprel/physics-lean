import FromAxioms.AffineBit
import FromAxioms.StateCount
import FromAxioms.SharedBall
import FromAxioms.Reversible
import FromAxioms.Evolution
import FromAxioms.Turns

/-!
# Finite geometry, tomography and exact laboratory hypotheses

A finite probability chart, a compact convex state set with interior, exact
availability of bit tests and paths connecting all pure states play distinct
roles. The source predicates separate finite coordinates from closure,
uniform approximation from exact tests, and paths within a chosen sector
from the single-sector case. The extra hypotheses here are explicit.
The time-translation law uses its own stationarity premise.
-/

namespace FromAxioms.PartOnePremises

open Set Metric Symmetries

noncomputable section

section Bit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Set V}

/-- **exact bit tests for the bit.** Every straight-line rule `s ↦ g s + b` with values from 0 to 1 on the
states is in the set `M` of measurements. -/
def AllMeasurements (S : Set V) (M : Set ((V →L[ℝ] ℝ) × ℝ)) : Prop :=
  ∀ g b, (∀ s ∈ S, 0 ≤ g s + b ∧ g s + b ≤ 1) → (g, b) ∈ M

/-- **The subspace conditions for the bit.** Take a measurement in `M` that surely says no on some state. The
states on which it surely says yes form a system with one level, so there is at most one. -/
def SureYesIsOneLevel (S : Set V) (M : Set ((V →L[ℝ] ℝ) × ℝ)) : Prop :=
  ∀ m ∈ M, (∃ s ∈ S, m.1 s + m.2 = 0) → {x ∈ S | m.1 x + m.2 = 1}.Subsingleton

omit [FiniteDimensional ℝ V] in
/-- **exact bit tests and the subspace conditions, stated apart, give the bundled form.** If `M` meets exact bit tests and the subspace conditions, then
`BitAxioms.SureYesIsUnique` holds. -/
theorem unique_of_single_and_exact_tests {M : Set ((V →L[ℝ] ℝ) × ℝ)} (h5 : AllMeasurements S M)
    (h3 : SureYesIsOneLevel S M) : BitAxioms.SureYesIsUnique S := by
  intro g b hr hz x hx y hy h1 h2
  exact h3 (g, b) (h5 g b hr) hz ⟨hx, h1⟩ ⟨hy, h2⟩

omit [FiniteDimensional ℝ V] in
/-- **The bundled form says no more than exact bit tests and the subspace conditions together.** `BitAxioms.SureYesIsUnique`
holds exactly when some set `M` of measurements meets both. For the converse take for `M`
all straight-line rules with values from 0 to 1 on the states. -/
theorem sureYesIsUnique_iff_split : BitAxioms.SureYesIsUnique S ↔
    ∃ M : Set ((V →L[ℝ] ℝ) × ℝ), AllMeasurements S M ∧ SureYesIsOneLevel S M := by
  refine ⟨fun hu => ⟨{m | ∀ s ∈ S, 0 ≤ m.1 s + m.2 ∧ m.1 s + m.2 ≤ 1}, fun _ _ h => h,
    fun m hm hz x hx y hy => hu m.1 m.2 hm hz x hx.1 y hy.1 hx.2 hy.2⟩, ?_⟩
  rintro ⟨M, h5, h3⟩
  exact unique_of_single_and_exact_tests h5 h3

omit [FiniteDimensional ℝ V] in
/-- **Every surface point is pure, from the axioms.** The probability representation (odds read by a map `e`
that tells states apart, closed under forgotten mixtures) gives convexity. finite state geometry gives a closed
set with an interior. exact bit tests (`h5`) and the subspace conditions (`h3`) give one sure-yes state per measurement. -/
theorem pure_surface_of_axioms {Q : Type*} (e : V →ᵃ[ℝ] PreparationRules.State Q)
    (he : Function.Injective e)
    (hmix : ∀ a ∈ e '' S, ∀ b ∈ e '' S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      PreparationRules.forgotten t a b ∈ e '' S)
    (finiteShape : FiniteShape S) {M : Set ((V →L[ℝ] ℝ) × ℝ)} (h5 : AllMeasurements S M)
    (h3 : SureYesIsOneLevel S M) : frontier S ⊆ S.extremePoints ℝ :=
  Ball.frontier_pure_of_faces_points S (AffineBit.convex_from_odds e he hmix) finiteShape.1.isClosed
    finiteShape.2 (BitAxioms.no_two_best_states S finiteShape.1 finiteShape.2 (unique_of_single_and_exact_tests h5 h3))

/-- **The symmetries are rotations, from preparation mixtures and finite state geometry.** Some state `c` is fixed by
every reversible change, each change acts on `x - c` by its linear part, and some dot product
is kept by every linear part. -/
theorem rotations_of_preparations {Q : Type*} (e : V →ᵃ[ℝ] PreparationRules.State Q)
    (he : Function.Injective e)
    (hmix : ∀ a ∈ e '' S, ∀ b ∈ e '' S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      PreparationRules.forgotten t a b ∈ e '' S)
    (finiteShape : FiniteShape S) :
    ∃ c ∈ S, (∀ g : Symmetry S, ∀ x, AffineBit.linearPart S g (x - c) = g.val x - c) ∧
      ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
        ∀ g : Symmetry S, ∀ u v,
          B (AffineBit.linearPart S g u) (AffineBit.linearPart S g v) = B u v := by
  have := symmetry_topologicalGroup finiteShape.1 finiteShape.2
  have := symmetry_compactSpace finiteShape.1 finiteShape.2
  obtain ⟨c, hc, hfix⟩ :=
    AffineBit.fixed_state finiteShape.1 finiteShape.2 (AffineBit.convex_from_odds e he hmix)
  obtain ⟨B, h1, h2, h3⟩ := FromAxioms.Averaging.exists_invariant_inner
    (AffineBit.linearPart S)
    (fun v => (AffineBit.linearPart_continuous S).clm_apply continuous_const)
  exact ⟨c, hc, fun g x => AffineBit.centered_action hfix g x, B, h1, h2, h3⟩

/-- **Pure states on one sphere, from pure-state reachability.** With finite state geometry and convexity, there are a center `c` and
a dot product `B` such that all pure states are at one `B`-distance from `c`. Only the part
of pure-state reachability that carries any pure state to any other is used, not the path. -/
theorem one_sphere_of_pure_paths (finiteShape : FiniteShape S) (hconv : Convex ℝ S)
    (h4 : AffineBit.SmoothlyTransitive S) :
    ∃ (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : V), c ∈ S ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      ∀ s ∈ S.extremePoints ℝ, ∀ t ∈ S.extremePoints ℝ,
        B (s - c) (s - c) = B (t - c) (t - c) := by
  have := symmetry_topologicalGroup finiteShape.1 finiteShape.2
  have := symmetry_compactSpace finiteShape.1 finiteShape.2
  obtain ⟨c, hc, hfix⟩ := AffineBit.fixed_state finiteShape.1 finiteShape.2 hconv
  obtain ⟨B, -, hpos, hB⟩ := FromAxioms.Averaging.exists_invariant_inner
    (AffineBit.linearPart S)
    (fun v => (AffineBit.linearPart_continuous S).clm_apply continuous_const)
  refine ⟨B, c, hc, hpos, fun s hs t ht => ?_⟩
  have key := FromAxioms.Averaging.states_on_one_sphere (AffineBit.linearPart S) B hB
    (c := 0) (fun g => map_zero _) (P := (fun x => x - c) '' S.extremePoints ℝ) ?_
    (s - c) ⟨s, hs, rfl⟩ (t - c) ⟨t, ht, rfl⟩
  · simpa using key
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨g, -, hg⟩ := h4 x hx y hy
    exact ⟨g, by rw [AffineBit.centered_action hfix, hg]⟩

/-- **The bit is a ball, from the axioms as Lean states them.** The probability representation, finite state geometry, pure-state reachability, exact bit tests and
the subspace conditions give round coordinates. -/
theorem ball_of_axioms {Q : Type*} (e : V →ᵃ[ℝ] PreparationRules.State Q)
    (he : Function.Injective e)
    (hmix : ∀ a ∈ e '' S, ∀ b ∈ e '' S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      PreparationRules.forgotten t a b ∈ e '' S)
    (finiteShape : FiniteShape S) (h4 : AffineBit.SmoothlyTransitive S)
    {M : Set ((V →L[ℝ] ℝ) × ℝ)} (h5 : AllMeasurements S M) (h3 : SureYesIsOneLevel S M) :
    ∃ c r T, AffineBit.Round S c r T :=
  AffineBit.affine_ball e he hmix finiteShape.1 finiteShape.2 h4 (unique_of_single_and_exact_tests h5 h3)

/-- **The count of Step 3 with finite state geometry as Lean states it.** As
`StateCount.dimension_choices_of_parts`, with the interior of the normalized bit read from
`FiniteShape`. -/
theorem dimension_choices_of_finite_shape (F : ℕ → StateCount.System)
    (h2 : ∀ a b, 1 ≤ a → 1 ≤ b → StateCount.LocalTomography (F a) (F b) (F (a * b)))
    (hprod : ∀ a b ha hb, StateCount.ProductPreparations (h2 a b ha hb))
    (h3 : ∀ n, 1 ≤ n → StateCount.ProperFace (F n) (F (n + 1)))
    (C : StateCount.WeightedChart (F 2) S) (finiteShape : FiniteShape S) :
    ∃ r : ℕ, 1 ≤ r ∧ Module.finrank ℝ V + 1 = 2 ^ r ∧ Module.finrank ℝ V = 2 ^ r - 1 :=
  StateCount.dimension_choices_of_parts F h2 hprod h3 C finiteShape.2

/-- **pure-state reachability rules out a line, from the axioms as Lean states them.** -/
theorem two_le_of_axioms [Nontrivial V] {Q : Type*} (e : V →ᵃ[ℝ] PreparationRules.State Q)
    (he : Function.Injective e)
    (hmix : ∀ a ∈ e '' S, ∀ b ∈ e '' S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      PreparationRules.forgotten t a b ∈ e '' S)
    (finiteShape : FiniteShape S) (h4 : AffineBit.SmoothlyTransitive S)
    {M : Set ((V →L[ℝ] ℝ) × ℝ)} (h5 : AllMeasurements S M) (h3 : SureYesIsOneLevel S M) :
    2 ≤ Module.finrank ℝ V :=
  AffineBit.two_le_of_affine_bit e he hmix finiteShape.1 finiteShape.2 h4 (unique_of_single_and_exact_tests h5 h3)

end Bit

/-! ## The classical bit -/

/-- **The classical bit fails pure-state reachability as Lean states it.** No reversible change joined to doing
nothing by a path of reversible changes carries the state 0 of the segment to the state 1. -/
theorem classical_bit_fails_pure_paths : ¬ AffineBit.SmoothlyTransitive (Icc (0 : ℝ) 1) := by
  intro h4
  have h0 : (0 : ℝ) ∈ (Icc (0 : ℝ) 1).extremePoints ℝ := by
    rw [Reversible.classical_bit_pure_states]; simp
  have h1 : (1 : ℝ) ∈ (Icc (0 : ℝ) 1).extremePoints ℝ := by
    rw [Reversible.classical_bit_pure_states]; simp
  obtain ⟨g, ⟨γ⟩, hg⟩ := h4 0 h0 1 h1
  have hcont : Continuous fun t => (γ.extend t).val (0 : ℝ) :=
    (AffineBit.action_continuous (Icc (0 : ℝ) 1)).comp
      (γ.continuous_extend.prodMk continuous_const)
  have hid := Reversible.classical_bit_cannot_flip_smoothly (fun t => (γ.extend t).val)
    (fun t => (γ.extend t).property) hcont (by rw [γ.extend_zero]; rfl)
  have := hid 1 0
  rw [γ.extend_one, hg] at this
  norm_num at this

/-- **The segment meets finite state geometry.** With `StateCount.classical_meets_count_hypotheses` this shows
that the hypotheses of `dimension_choices_of_finite_shape` can hold together. -/
theorem segment_finiteShape : FiniteShape (Icc (0 : ℝ) 1) :=
  ⟨isCompact_Icc, by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩⟩

/-- **The hypotheses of `dimension_choices_of_finite_shape` can hold together.** Classical probability,
with the segment as its bit, meets local tomography (`h2`) with product preparations for that same `h2`,
the proper faces of the subspace conditions, the weight chart, and finite state geometry, all at once. -/
theorem count_hypotheses_can_hold :
    ∃ h2 : ∀ a b, 1 ≤ a → 1 ≤ b → StateCount.LocalTomography (StateCount.classicalSystem a)
        (StateCount.classicalSystem b) (StateCount.classicalSystem (a * b)),
      (∀ a b ha hb, StateCount.ProductPreparations (h2 a b ha hb)) ∧
      (∀ n, 1 ≤ n → Nonempty (StateCount.ProperFace (StateCount.classicalSystem n)
        (StateCount.classicalSystem (n + 1)))) ∧
      Nonempty (StateCount.WeightedChart (StateCount.classicalSystem 2) (Icc (0 : ℝ) 1)) ∧
      FiniteShape (Icc (0 : ℝ) 1) := by
  obtain ⟨-, h3, hC, -⟩ := StateCount.classical_meets_count_hypotheses
  exact ⟨fun a b _ _ => (StateCount.classical_meets_parts a b).choose,
    fun a b _ _ => (StateCount.classical_meets_parts a b).choose_spec, h3, hC,
    segment_finiteShape⟩

/-- **The coin's reversible changes, in probability coordinates.** The coin's states are the odds of
its one question (`PreparationRules.one_question_segment`). A reversible change of that set, in the
sense of `Symmetries.reversible`, leaves every state alone or flips it. -/
theorem coin_reversible (T : ℝ ≃ᵃ[ℝ] ℝ)
    (hT : T ∈ reversible (PreparationRules.outcomeProb () '' PreparationRules.preparations Unit)) :
    (∀ x, T x = x) ∨ (∀ x, T x = 1 - x) := by
  rw [mem_reversible, PreparationRules.one_question_segment] at hT
  exact Reversible.classical_bit_reversible T hT

/-! ## local tomography and the counts of real and quaternion quantum theory -/

/-- local tomography alone bounds the count of a pair by the product of the counts of its parts: the table
of local statistics tells weighted preparations apart, so it is one to one on their span. -/
theorem count_le_of_tomography {A B P : StateCount.System} (T : StateCount.LocalTomography A B P) :
    P.count ≤ A.count * B.count := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (StateCount.System.injective T.table T.separates)
  rwa [Module.finrank_tensorProduct] at h

/-- **Real counts break local tomography itself.** No family of systems whose `N`-level member spans
`N (N + 1) / 2` dimensions meets `StateCount.LocalTomography` for two bits: the pair would
need 10 numbers, and local tables supply only `3 * 3 = 9`. -/
theorem real_counts_break_tomography (F : ℕ → StateCount.System)
    (hF : ∀ N, 1 ≤ N → (F N).count = Counting.Kreal N)
    (h2 : StateCount.LocalTomography (F 2) (F 2) (F 4)) : False := by
  have h := count_le_of_tomography h2
  rw [hF 4 (by norm_num), hF 2 (by norm_num)] at h
  revert h
  decide

/-- **Quaternion counts break local tomography with product preparations.** Two quaternion bits have 28
numbers, but local tomography together with independent preparations of the parts asks for `6 * 6 = 36`.
local tomography alone does not exclude them: 28 is below 36. -/
theorem quaternion_counts_break_products (F : ℕ → StateCount.System)
    (hF : ∀ N, 1 ≤ N → (F N).count = Counting.Kquaternion N)
    (h2 : ∀ a b, 1 ≤ a → 1 ≤ b → StateCount.LocalTomography (F a) (F b) (F (a * b)))
    (hprod : ∀ a b ha hb, StateCount.ProductPreparations (h2 a b ha hb)) : False := by
  have h : (F 4).count = (F 2).count * (F 2).count :=
    ((h2 2 2 (by norm_num) (by norm_num)).withProducts
      (hprod 2 2 (by norm_num) (by norm_num))).count_product
  rw [hF 4 (by norm_num), hF 2 (by norm_num)] at h
  revert h
  decide

/-- A system of `k` free coordinates: every vector is a weighted preparation. -/
def freeSystem (k : ℕ) : StateCount.System where
  V := Fin k → ℝ
  states := univ
  zero := trivial
  plus := fun _ _ => trivial
  scale := fun _ _ _ => trivial

/-- The free system spans `k` dimensions. -/
theorem freeSystem_count (k : ℕ) : (freeSystem k).count = k := by
  change Module.finrank ℝ (Submodule.span ℝ (univ : Set (Fin k → ℝ))) = k
  rw [Submodule.span_univ, finrank_top, Module.finrank_fin_fun]

/-- **The count hypotheses alone can hold.** Families with the real and with the quaternion
counts exist. So the two theorems above refute local tomography for them, not an empty assumption. -/
theorem counts_can_hold :
    (∀ N, 1 ≤ N → (freeSystem (Counting.Kreal N)).count = Counting.Kreal N) ∧
    (∀ N, 1 ≤ N → (freeSystem (Counting.Kquaternion N)).count = Counting.Kquaternion N) :=
  ⟨fun _ _ => freeSystem_count _, fun _ _ => freeSystem_count _⟩

/-! ## the subspace conditions for the pair, with the shared bit meeting the definitions -/

section Shared

open ThreeDimensions TwoBits

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The shared bit is a ball, from the definitions.** Suppose the states of the pair that
never read `01` or `10` are an injective straight-line copy `φ '' X` of a state set `X` that
meets finite state geometry (`FiniteShape`), is convex under preparation mixtures, meets pure-state reachability (`SmoothlyTransitive`), and meets
exact bit tests and the subspace conditions for some set `M` of measurements. That `X` has dimension `n + 1`, as each of the
two bits does, is assumed (`hdim`). Then `TwoBits.SharedIsBit 𝒮` holds. The proof moves `X`
to a center that no symmetry moves and hands it to `SharedBall.sharedIsBit_of_axioms`. -/
theorem sharedIsBit_of_bit_axioms {n : ℕ} (hdim : Module.finrank ℝ V = n + 1) (X : Set V)
    (finiteShape : FiniteShape X) (hconv : Convex ℝ X) (h4 : AffineBit.SmoothlyTransitive X)
    {M : Set ((V →L[ℝ] ℝ) × ℝ)} (h5 : AllMeasurements X M) (h3 : SureYesIsOneLevel X M)
    (𝒮 : Set (Pair n)) (φ : V →ᵃ[ℝ] Pair n)
    (hφ : Function.Injective φ) (hφX : φ '' X = sharedBit 𝒮) : SharedIsBit 𝒮 := by
  have := symmetry_topologicalGroup finiteShape.1 finiteShape.2
  have := symmetry_compactSpace finiteShape.1 finiteShape.2
  obtain ⟨c, -, hfix⟩ := AffineBit.fixed_state finiteShape.1 finiteShape.2 hconv
  let F := BallFromSymmetry.toCoordinates (LinearEquiv.refl ℝ V) c
  have hint : (interior (F '' X)).Nonempty := by
    rw [← F.image_interior]
    exact finiteShape.2.image _
  have trans : ∀ a ∈ (F '' X).extremePoints ℝ, ∀ b ∈ (F '' X).extremePoints ℝ,
      ∃ g : Symmetry X, AffineBit.linearPart X g a = b := by
    intro a ha b hb
    have h := BallFromSymmetry.extremePoints_toCoordinates_subset (LinearEquiv.refl ℝ V) c X
    obtain ⟨x, hx, rfl⟩ := h ha
    obtain ⟨y, hy, rfl⟩ := h hb
    obtain ⟨g, _, hg⟩ := h4 x hx y hy
    exact ⟨g, (AffineBit.centered_action hfix g x).trans (by rw [hg]; rfl)⟩
  have hback : (fun x => (AffineEquiv.constVAdd ℝ V c) (F x)) = id := by
    funext x
    simp [F, BallFromSymmetry.toCoordinates_apply]
  refine SharedBall.sharedIsBit_of_axioms hdim (AffineBit.linearPart X)
    (fun v => (AffineBit.linearPart_continuous X).clm_apply continuous_const) (F '' X)
    (finiteShape.1.image F.continuous) (BallFromSymmetry.convex_toCoordinates _ c hconv) hint
    (AffineBit.centered_invariant hfix) trans
    (AffineBit.unique_translated (unique_of_single_and_exact_tests h5 h3) c) 𝒮
    (φ.comp (AffineEquiv.constVAdd ℝ V c).toAffineMap)
    (hφ.comp (AffineEquiv.constVAdd ℝ V c).injective) ?_
  have hb : ∀ x, (AffineEquiv.constVAdd ℝ V c) (F x) = x := fun x => congrFun hback x
  rw [AffineMap.coe_comp, AffineEquiv.coe_toAffineMap, image_image]
  simp only [Function.comp_apply, hb]
  exact hφX

end Shared

/-! ## The time part of frame symmetry -/

open scoped Matrix

/-- **The time part of frame symmetry.** Let `E t₁ t₂` be the change of an isolated system from time `t₁`
to time `t₂`. The laws are the same at every time: moving both ends by the same amount `a`
gives the same change. `Relativity.Frames.Relativity` states frame symmetry for changes of frame only, so
this part is named on its own. -/
def TimeShift {M : Type*} (E : ℝ → ℝ → M) : Prop :=
  ∀ t₁ t₂ a, E (t₁ + a) (t₂ + a) = E t₁ t₂

/-- **The group law from frame symmetry.** Changes that compose and meet `TimeShift` give
`U (s + t) = U s * U t` for `U t = E 0 t`. -/
theorem group_law_of_TimeShift {M : Type*} [Monoid M] (E : ℝ → ℝ → M)
    (hcomp : ∀ t₁ t₂ t₃, E t₂ t₃ * E t₁ t₂ = E t₁ t₃) (hSymmetry : TimeShift E) (s t : ℝ) :
    E 0 (s + t) = E 0 s * E 0 t :=
  Evolution.group_law E hcomp hSymmetry s t

/-- **Schrödinger's equation with the time part of frame symmetry.** As
`Evolution.schrodinger_from_composition`, with its shift hypothesis read from `TimeShift`. -/
theorem schrodinger_of_TimeShift {N : ℕ} (E : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (hcomp : ∀ t₁ t₂ t₃, Evolution.EqUpToPhase (E t₂ t₃ * E t₁ t₂) (E t₁ t₃))
    (hSymmetry : TimeShift E)
    (hunit : ∀ t, (E 0 t)ᴴ * E 0 t = 1) (hcont : ∀ i j, Continuous fun t => E 0 t i j) :
    ∃ φ : ℝ → ℂ, Continuous φ ∧ (∀ t, ‖φ t‖ = 1) ∧ ∃ H : Matrix (Fin N) (Fin N) ℂ,
      H.IsHermitian ∧ ∀ t i j, HasDerivAt (fun s => (φ s • E 0 s) i j)
        ((-(Complex.I • H) * (φ t • E 0 t)) i j) t :=
  Evolution.schrodinger_from_composition E hcomp
    (fun t₁ t₂ a => ⟨1, by simp, by rw [hSymmetry, one_smul]⟩) hunit hcont

/-- **`TimeShift` can hold, with changes that are not trivial.** Growth by `exp (t₂ - t₁)`
composes and depends only on the length of the stretch of time. -/
theorem timeShift_exp :
    (∀ t₁ t₂ t₃ : ℝ, Real.exp (t₃ - t₂) * Real.exp (t₂ - t₁) = Real.exp (t₃ - t₁)) ∧
      TimeShift (fun t₁ t₂ : ℝ => Real.exp (t₂ - t₁)) := by
  refine ⟨fun t₁ t₂ t₃ => by rw [← Real.exp_add]; ring_nf, fun t₁ t₂ a => ?_⟩
  simp only
  ring_nf

/-- The turns of a qubit about one axis, as changes in time: from `t₁` to `t₂` the ball turns
by the angle `t₂ - t₁`. -/
def qubitChange (t₁ t₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Qubit.U (t₂ - t₁)

/-- **The hypotheses of `schrodinger_of_TimeShift` can hold together.** The changes
`qubitChange` compose exactly, so up to the phase `1`. They meet `TimeShift`, are unitary, and
change continuously in time. -/
theorem timeShift_qubit :
    (∀ t₁ t₂ t₃, Evolution.EqUpToPhase (qubitChange t₂ t₃ * qubitChange t₁ t₂)
      (qubitChange t₁ t₃)) ∧ TimeShift qubitChange ∧
    (∀ t, (qubitChange 0 t)ᴴ * qubitChange 0 t = 1) ∧
    ∀ i j, Continuous fun t => qubitChange 0 t i j := by
  refine ⟨fun t₁ t₂ t₃ => ⟨1, by simp, ?_⟩, fun t₁ t₂ a => ?_, fun t => Qubit.U_unitary _,
    fun i j => ?_⟩
  · rw [one_smul, qubitChange, qubitChange, qubitChange, ← Qubit.U_add]
    congr 1
    ring
  · rw [qubitChange, qubitChange]
    congr 1
    ring
  · simpa [qubitChange] using Evolution.qubit_turn_continuous i j

/-! ## pure-state reachability gives the turns of `Turns.BitGroup` -/

section BitTurns

open ThreeDimensions TwoBits

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Set V}

local notation "Ed" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

/-- The matrix `AffineBit.rotation T g` acts on a list of ball coordinates as the linear part
of `g` acts on the point with those coordinates. -/
theorem rotation_mulVec (T : V ≃ₗ[ℝ] Ed) (g : Symmetry S) (w : Ed) :
    AffineBit.rotation T g *ᵥ w.ofLp = (T (AffineBit.linearPart S g (T.symm w))).ofLp := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin (Module.finrank ℝ V)) ℝ).sum_repr w]
  funext i
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    Matrix.mulVec, dotProduct, AffineBit.rotation, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The matrices of symmetries multiply as the symmetries compose. -/
theorem rotation_mul (T : V ≃ₗ[ℝ] Ed) (g h : Symmetry S) :
    AffineBit.rotation T (g * h) = AffineBit.rotation T g * AffineBit.rotation T h := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have hw : (Pi.single j 1 : Fin (Module.finrank ℝ V) → ℝ) =
      (WithLp.toLp 2 (Pi.single j 1) : Ed).ofLp := rfl
  rw [hw, ← Matrix.mulVec_mulVec, rotation_mulVec T (g * h), rotation_mulVec T h,
    rotation_mulVec T g, WithLp.toLp_ofLp, LinearEquiv.symm_apply_apply, map_mul]
  rfl

/-- In round coordinates the matrix of the inverse symmetry is the transpose. -/
theorem rotation_inv {c : V} {r : ℝ} {T : V ≃ₗ[ℝ] Ed} (hR : AffineBit.Round S c r T)
    (g : Symmetry S) : AffineBit.rotation T g⁻¹ = (AffineBit.rotation T g)ᵀ := by
  have h1 : AffineBit.rotation T g * AffineBit.rotation T g⁻¹ = 1 := by
    rw [← rotation_mul, mul_inv_cancel, AffineBit.rotation_one]
  calc AffineBit.rotation T g⁻¹
      = ((AffineBit.rotation T g)ᵀ * AffineBit.rotation T g) * AffineBit.rotation T g⁻¹ := by
        rw [hR.orthogonal, Matrix.one_mul]
    _ = (AffineBit.rotation T g)ᵀ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-- **pure-state reachability in round coordinates.** Any unit vector is carried to any other by the linear part
of a symmetry that is joined to doing nothing by a path of symmetries. -/
theorem round_carries [Nontrivial V] {c : V} {r : ℝ} {T : V ≃ₗ[ℝ] Ed}
    (hR : AffineBit.Round S c r T) (h4 : AffineBit.SmoothlyTransitive S) (x y : Ed)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ g : Symmetry S, Joined 1 g ∧ T (AffineBit.linearPart S g (T.symm x)) = y := by
  have hsph : ∀ z : Ed, ‖z‖ = 1 →
      r • z ∈ BallFromSymmetry.toCoordinates T c '' S.extremePoints ℝ := by
    intro z hz
    rw [hR.pure, mem_sphere_zero_iff_norm, norm_smul, hz, mul_one,
      Real.norm_of_nonneg hR.positive.le]
  obtain ⟨p, hp, ep⟩ := hsph x hx
  obtain ⟨q, hq, eq'⟩ := hsph y hy
  obtain ⟨g, path, hg⟩ := h4 p hp q hq
  refine ⟨g, path, ?_⟩
  apply smul_right_injective Ed hR.positive.ne'
  dsimp only
  rw [← map_smul, ← map_smul, ← map_smul, ← ep, BallFromSymmetry.toCoordinates_apply,
    LinearEquiv.symm_apply_apply, AffineBit.centered_action hR.fixed, hg]
  exact eq'

/-- The `d = n + 1` ball coordinates relabelled as `Coord n`, by some fixed relabelling. -/
def coordEquiv {n : ℕ} (hdim : Module.finrank ℝ V = n + 1) :
    Fin (Module.finrank ℝ V) ≃ Coord n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, hdim, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
      add_comm])

/-- A symmetry of the bit as a matrix on `Coord n`, in the ball coordinates `T`. -/
def coordTurn {n : ℕ} (hdim : Module.finrank ℝ V = n + 1) (T : V ≃ₗ[ℝ] Ed)
    (g : Symmetry S) : Matrix (Coord n) (Coord n) ℝ :=
  Matrix.reindex (coordEquiv hdim) (coordEquiv hdim) (AffineBit.rotation T g)

/-- **The turns of the bit.** The symmetries joined to doing nothing by a path of symmetries,
as matrices on `Coord n`, together with their limits. -/
def bitTurns (S : Set V) {n : ℕ} (hdim : Module.finrank ℝ V = n + 1) (T : V ≃ₗ[ℝ] Ed) :
    Set (Matrix (Coord n) (Coord n) ℝ) :=
  closure (coordTurn (S := S) hdim T '' pathComponent 1)

theorem coordTurn_one {n : ℕ} (hdim : Module.finrank ℝ V = n + 1) (T : V ≃ₗ[ℝ] Ed) :
    coordTurn (S := S) hdim T 1 = 1 := by
  rw [coordTurn, AffineBit.rotation_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem coordTurn_mul {n : ℕ} (hdim : Module.finrank ℝ V = n + 1) (T : V ≃ₗ[ℝ] Ed)
    (g h : Symmetry S) : coordTurn hdim T (g * h) = coordTurn hdim T g * coordTurn hdim T h := by
  rw [coordTurn, coordTurn, coordTurn, rotation_mul, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem coordTurn_continuous {n : ℕ} (hdim : Module.finrank ℝ V = n + 1) (T : V ≃ₗ[ℝ] Ed) :
    Continuous (coordTurn (S := S) hdim T) :=
  continuous_matrix fun i j => by
    simpa [coordTurn, Matrix.reindex_apply] using
      AffineBit.rotation_continuous (S := S) T ((coordEquiv hdim).symm i)
        ((coordEquiv hdim).symm j)

/-- A symmetry joined to doing nothing gives a matrix joined to `1` by turns of the bit. -/
theorem joinedIn_coordTurn {n : ℕ} (hdim : Module.finrank ℝ V = n + 1) (T : V ≃ₗ[ℝ] Ed)
    {g : Symmetry S} (hg : Joined 1 g) :
    JoinedIn (coordTurn (S := S) hdim T '' pathComponent 1) 1 (coordTurn hdim T g) := by
  obtain ⟨γ⟩ := hg
  refine ⟨((γ.map (coordTurn_continuous hdim T)).cast (coordTurn_one hdim T).symm rfl),
    fun t => ⟨γ t, ?_, rfl⟩⟩
  have hpc : IsPathConnected (γ.extend '' Icc (0 : ℝ) 1) :=
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one)).image
      γ.continuous_extend
  exact hpc.subset_pathComponent ⟨0, left_mem_Icc.2 zero_le_one, γ.extend_zero⟩
    ⟨t, t.2, γ.extend_extends' t⟩

/-- **pure-state reachability as Lean states it gives `Turns.BitGroup`.** Let the bit meet finite state geometry and pure-state reachability and have
round coordinates `T` (the ball box), in `n + 1` dimensions. Then its turns `bitTurns` are a
closed group of orthogonal matrices, and any unit vector is carried to any other by one of
them that is joined to `1` by a path of turns. This is the form of pure-state reachability that
`Turns.link_needs_three_of_transitive` takes. -/
theorem bitGroup_of_pure_paths {n : ℕ} (hdim : Module.finrank ℝ V = n + 1) (finiteShape : FiniteShape S)
    (h4 : AffineBit.SmoothlyTransitive S) {c : V} {r : ℝ} {T : V ≃ₗ[ℝ] Ed}
    (hR : AffineBit.Round S c r T) : Turns.BitGroup (bitTurns S hdim T) := by
  have := symmetry_topologicalGroup finiteShape.1 finiteShape.2
  have : Nontrivial V :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := V) (by rw [hdim]; exact Nat.succ_pos n)
  have hT : ∀ g : Symmetry S, (coordTurn hdim T g)ᵀ = coordTurn hdim T g⁻¹ := by
    intro g
    rw [coordTurn, coordTurn, Matrix.transpose_reindex, rotation_inv hR]
  refine ⟨subset_closure ⟨1, mem_pathComponent_self 1, coordTurn_one hdim T⟩,
    fun A hA B hB => ?_, fun A hA => ?_, fun A hA => ?_, isClosed_closure,
    fun u v hu hv => ?_⟩
  · refine map_mem_closure₂ (f := (· * ·)) (continuous_fst.matrix_mul continuous_snd) hA hB ?_
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    have hgh : Joined (1 * 1) (g * h) := Joined.mul hg hh
    rw [one_mul] at hgh
    exact ⟨g * h, hgh, coordTurn_mul hdim T g h⟩
  · refine map_mem_closure continuous_id.matrix_transpose hA ?_
    rintro _ ⟨g, hg, rfl⟩
    have hg' : Joined (1 : Symmetry S)⁻¹ g⁻¹ := Joined.inv hg
    rw [inv_one] at hg'
    exact ⟨g⁻¹, hg', (hT g).symm⟩
  · have hcl : IsClosed {A : Matrix (Coord n) (Coord n) ℝ | Aᵀ * A = 1} :=
      isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
    refine closure_minimal ?_ hcl hA
    rintro _ ⟨g, -, rfl⟩
    change (coordTurn hdim T g)ᵀ * coordTurn hdim T g = 1
    rw [hT, ← coordTurn_mul, inv_mul_cancel, coordTurn_one]
  · set e := coordEquiv (V := V) hdim
    have hunit : ∀ w : Coord n → ℝ, w ⬝ᵥ w = 1 → ‖(WithLp.toLp 2 (w ∘ e) : Ed)‖ = 1 := by
      intro w hw
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, ← hw]
      simp only [Real.norm_eq_abs, sq, abs_mul_abs_self, Function.comp_apply, dotProduct]
      exact Equiv.sum_comp e (fun k => w k * w k)
    obtain ⟨g, hg, hgv⟩ := round_carries hR h4 _ _ (hunit u hu) (hunit v hv)
    refine ⟨coordTurn hdim T g, subset_closure ⟨g, hg, rfl⟩,
      (joinedIn_coordTurn hdim T hg).mono subset_closure, ?_⟩
    have h1 : AffineBit.rotation T g *ᵥ (u ∘ e) = v ∘ e :=
      (rotation_mulVec T g (WithLp.toLp 2 (u ∘ e))).trans (congrArg WithLp.ofLp hgv)
    rw [coordTurn, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, h1]
    funext i
    exact congrArg v (e.apply_symm_apply i)

/-- In any round coordinates the turns of the bit are rotations: orthogonal, of determinant
one. -/
theorem bitTurns_subset_rotations {n : ℕ} (hdim : Module.finrank ℝ V = n + 1)
    (finiteShape : FiniteShape S) (h4 : AffineBit.SmoothlyTransitive S) {c : V} {r : ℝ}
    {T : V ≃ₗ[ℝ] Ed} (hR : AffineBit.Round S c r T) :
    bitTurns S hdim T ⊆ Matrix.specialOrthogonalGroup (Coord n) ℝ := by
  obtain ⟨hcore, -⟩ := (bitGroup_of_pure_paths hdim finiteShape h4 hR).core
  refine Subset.trans (closure_mono ?_) hcore.rotations
  rintro _ ⟨g, hg, rfl⟩
  exact (joinedIn_coordTurn hdim T hg).mono subset_closure

/-- **Two bits link in at most three dimensions, with pure-state reachability as Lean states it.** As
`Turns.link_needs_three_of_transitive`, with its group of turns `hG` derived from finite state geometry and pure-state reachability
of the bit and its round coordinates (`bitGroup_of_pure_paths`). Locality (`hloc`) is stated for the
turns of the bit in those coordinates. That the pair's coordinates `Pair n` are those same
coordinates is part of `hloc`, not derived. `SphereRecovery.turns_from_transitivity`
supplies `hTT`. -/
theorem link_needs_three_of_pure_paths (hTT : Turns.TurnsFromTransitivity) {n : ℕ}
    (hdim : Module.finrank ℝ V = n + 1) (finiteShape : FiniteShape S)
    (h4 : AffineBit.SmoothlyTransitive S) {c : V} {r : ℝ} {T : V ≃ₗ[ℝ] Ed}
    (hR : AffineBit.Round S c r T) (𝒮 : Set (Pair n))
    (hloc : ∀ A ∈ bitTurns S hdim T, ∀ B ∈ bitTurns S hdim T, A *ᵥ pole n = pole n →
      B *ᵥ pole n = pole n → ∀ ω ∈ 𝒮, Turns.localPair A B ω ∈ 𝒮)
    (hP : Turns.Nonneg 𝒮) (hSubspace : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1)
    (hn : Even n) : n + 1 ≤ 3 :=
  Turns.link_needs_three_of_transitive hTT 𝒮 _ (bitGroup_of_pure_paths hdim finiteShape h4 hR) hloc hP hSubspace hn

end BitTurns

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **The system hypotheses of `link_needs_three_of_pure_paths` can hold together.**
The bit is the unit ball of three dimensions and the pair is two qubits. The ball
meets finite state geometry and pure-state reachability and has round coordinates `T`. In any such coordinates the turns of the bit
are rotations (`bitTurns_subset_rotations`), and two qubits allow every rotation that keeps
the pole on either half (`Turns.qubitShared_local`). -/
theorem link_hypotheses_can_hold :
    ∃ hdim : Module.finrank ℝ R3 = 2 + 1, FiniteShape (closedBall (0 : R3) 1) ∧
      AffineBit.SmoothlyTransitive (closedBall (0 : R3) 1) ∧
      ∃ (c : R3) (r : ℝ) (T : R3 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ R3))),
        AffineBit.Round (closedBall (0 : R3) 1) c r T ∧
        (∀ A ∈ bitTurns (closedBall (0 : R3) 1) hdim T,
          ∀ B ∈ bitTurns (closedBall (0 : R3) 1) hdim T,
          A *ᵥ ThreeDimensions.pole 2 = ThreeDimensions.pole 2 →
          B *ᵥ ThreeDimensions.pole 2 = ThreeDimensions.pole 2 →
          ∀ ω ∈ ThreeDimensions.qubitShared, Turns.localPair A B ω ∈ ThreeDimensions.qubitShared) ∧
        Turns.Nonneg ThreeDimensions.qubitShared ∧
        Module.finrank ℝ (vectorSpan ℝ (ThreeDimensions.sharedBit ThreeDimensions.qubitShared))
          = 2 + 1 ∧ Even 2 := by
  have hdim : Module.finrank ℝ R3 = 2 + 1 := by simp
  obtain ⟨he, hmix, hS, hi, h4, hu⟩ :=
    AffineBit.ball_meets_affine_hypotheses (V := R3) (by simp)
  obtain ⟨c, r, T, hR⟩ := AffineBit.affine_ball AffineBit.innerOdds he hmix hS hi h4 hu
  have finiteShape : FiniteShape (closedBall (0 : R3) 1) := ⟨hS, hi⟩
  obtain ⟨-, hloc, hP, hSubspace, -⟩ := Turns.qubit_meets_transitive_hypotheses
  refine ⟨hdim, finiteShape, h4, c, r, T, hR, fun A hA B hB => hloc A ?_ B ?_, hP, hSubspace, even_two⟩
  · exact bitTurns_subset_rotations hdim finiteShape h4 hR hA
  · exact bitTurns_subset_rotations hdim finiteShape h4 hR hB

/-! ## The definitions can hold together: the unit disk -/

section Disk

open ThreeDimensions TwoBits

/-- The unit disk in the complex plane, a ball of two real dimensions. -/
abbrev disk : Set ℂ := closedBall 0 1

/-- The disk read on the pair, as the states `(x, x, 1)`: both bits agree, and the table of
correlations is the identity, so the pair never reads `01` or `10`. -/
def diskPair : ℂ →ᵃ[ℝ] Pair 1 :=
  let v : ℂ →ₗ[ℝ] (Coord 1 → ℝ) :=
    LinearMap.pi (Sum.elim (fun _ => Complex.reLm) (fun _ => Complex.imLm))
  (v.prod (v.prod 0)).toAffineMap + AffineMap.const ℝ ℂ ((0, 0, 1) : Pair 1)

theorem diskPair_apply (z : ℂ) :
    diskPair z = (Sum.elim (fun _ => z.re) (fun _ => z.im),
      Sum.elim (fun _ => z.re) (fun _ => z.im), 1) := by
  simp only [diskPair]
  ext i <;> first
    | (rcases i with u | j <;> simp)

theorem diskPair_injective : Function.Injective diskPair := by
  intro z w h
  rw [diskPair_apply, diskPair_apply] at h
  have h1 := congrFun (congrArg Prod.fst h) (Sum.inl ())
  have h2 := congrFun (congrArg Prod.fst h) (Sum.inr 0)
  simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
  exact Complex.ext h1 h2

theorem diskPair_shared : sharedBit (diskPair '' disk) = diskPair '' disk := by
  ext ω
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩ <;>
  · obtain ⟨z, -, rfl⟩ := h
    rw [diskPair_apply]
    simp only [weight, Matrix.one_mulVec, dotProduct_neg, neg_dotProduct]
    simp [pole, dotProduct, Fintype.sum_sum_type]

/-- **The definitions can hold together.** The unit disk of the complex plane, read by the
questions `AffineBit.innerOdds`, satisfies the preparation rules, finite state geometry, pure-state reachability, and the subspace conditions with exact bit tests, each as Lean
states it (`AffineBit.ball_meets_affine_hypotheses`), and the subspace conditions and exact bit tests also in the split form
above. With `diskPair` it is the shared bit of a set of states of a pair, of dimension `1 + 1`.
So the hypotheses of every theorem in this file can hold at once, apart from the counts of
`real_counts_break_tomography` and `quaternion_counts_break_products`, which `counts_can_hold`
witnesses. -/
theorem disk_meets_bit_axioms :
    Function.Injective (AffineBit.innerOdds : ℂ →ᵃ[ℝ] PreparationRules.State ℂ) ∧
    (∀ a ∈ AffineBit.innerOdds '' disk, ∀ b ∈ AffineBit.innerOdds '' disk, ∀ t : ℝ,
      0 ≤ t → t ≤ 1 → PreparationRules.forgotten t a b ∈ AffineBit.innerOdds '' disk) ∧
    FiniteShape disk ∧ Convex ℝ disk ∧ AffineBit.SmoothlyTransitive disk ∧
    BitAxioms.SureYesIsUnique disk ∧
    (∃ M, AllMeasurements disk M ∧ SureYesIsOneLevel disk M) ∧
    Module.finrank ℝ ℂ = 1 + 1 ∧ Function.Injective diskPair ∧
    diskPair '' disk = sharedBit (diskPair '' disk) := by
  obtain ⟨he, hmix, hS, hi, h4, hu⟩ :=
    AffineBit.ball_meets_affine_hypotheses (V := ℂ) (by rw [Complex.finrank_real_complex])
  exact ⟨he, hmix, ⟨hS, hi⟩, convex_closedBall _ _, h4, hu,
    ⟨{m | ∀ s ∈ disk, 0 ≤ m.1 s + m.2 ∧ m.1 s + m.2 ≤ 1}, fun _ _ h => h,
      fun m hm hz x hx y hy => hu m.1 m.2 hm hz x hx.1 y hy.1 hx.2 hy.2⟩,
    Complex.finrank_real_complex, diskPair_injective, diskPair_shared.symm⟩

end Disk

end

end FromAxioms.PartOnePremises
