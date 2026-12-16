import FromAxioms.PairTables
import FromAxioms.QubitFromPairs
import FromAxioms.Spread
import FromAxioms.SphereThree

/-!
# From one family of preparations to the Bloch ball

The dimension, the group and the state set used for the pair all come from
the same model. The model distinguishes the consecutive faces used in counting,
the particular mismatch face of a pair and the uniqueness assumption on the bit.
`SphereRecovery` supplies the pole turns and proves `bit_dimension` for this model.
-/

namespace FromAxioms.QubitFromModel

open Metric Set Matrix ThreeDimensions TwoBits BitCoords StateCount PairTables Turns
open scoped RealInnerProductSpace

noncomputable section

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  {F : ℕ → StateCount.System}

/-- Inputs on preparations and their changes, before choosing coordinates. -/
structure Model (ρ : G →* (V →L[ℝ] V)) (S : Set V) (F : ℕ → StateCount.System)
    (H : Type*) [Group H] where
  cont : ∀ v, Continuous fun g => ρ g v
  compact : IsCompact S
  convex : Convex ℝ S
  inside : (interior S).Nonempty
  stable : ∀ g, ρ g '' S ⊆ S
  paths : PurePaths ρ S
  unique : BitAxioms.SureYesIsUnique S
  tables : ∀ a b, 1 ≤ a → 1 ≤ b → LocalTables (F a) (F b) (F (a * b))
  faces : ∀ m, 1 ≤ m → ProperFace (F m) (F (m + 1))
  chart : WeightedChart (F 2) S
  positive : LocalOddsNonneg chart (tables 2 2 (by decide) (by decide))
  shared : PairFaceIsBit chart (tables 2 2 (by decide) (by decide))
  action : PairAction chart (tables 2 2 (by decide) (by decide)) H
  local_changes : LocalChanges chart (tables 2 2 (by decide) (by decide)) inside action ρ

variable (M : Model ρ S F H) {n : ℕ}

abbrev Model.table := M.tables 2 2 (by decide) (by decide)

abbrev Model.states (K : V ≃ᵃ[ℝ] (Coord n → ℝ)) := pairStates M.chart M.table K

abbrev Model.changes (K : V ≃ᵃ[ℝ] (Coord n → ℝ)) :=
  pairGroup M.chart M.table K M.inside M.action

/-- The same chart gives the hypotheses of both the dimension and pair theorems. -/
structure Coordinates (K : V ≃ᵃ[ℝ] (Coord n → ℝ)) : Prop where
  dim : Module.finrank ℝ V = n + 1
  count : StateCount.K F 2 = n + 2
  ball : K '' S = unitBall n
  pole_eq : K M.shared.poleState = pole n
  group : BitGroup (range (coordMatrix ρ K))
  local_mem : ∀ A ∈ range (coordMatrix ρ K), ∀ B ∈ range (coordMatrix ρ K),
    ∃ T ∈ M.changes K, ∀ ω, T ω = localPair A B ω
  products : ∀ ω ∈ M.states K, ∀ e f, IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f
  shared : SharedIsBit (M.states K)
  prepared : ∀ x ∈ unitBall n, ∀ y ∈ unitBall n, (x, y, vecMulVec x y) ∈ M.states K

theorem model_meets_pair_hypotheses :
    ∃ (n : ℕ) (K : V ≃ᵃ[ℝ] (Coord n → ℝ)), Coordinates M K := by
  obtain ⟨n, K, c, hd, hk, h₀, hc, hK, hp, hG⟩ :=
    exists_coord_chart ρ M.cont S M.compact M.convex M.inside M.stable M.paths M.unique
      F M.tables M.faces M.chart M.shared.pure
  refine ⟨n, K, hd, hk, hK, hp, hG, ?_,
    pairStates_products _ _ K hK M.positive,
    sharedIsBit_of_properFace _ _ K hK M.positive M.shared hp M.inside,
    fun _ hx _ hy => product_mem_pairStates _ _ K hK hx hy⟩
  rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
  exact localPair_mem _ _ K M.inside M.action ρ h₀ hc M.local_changes g h

variable {M} {K : V ≃ᵃ[ℝ] (Coord n → ℝ)}

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem Coordinates.local_closed (h : Coordinates M K) :
    ∀ A ∈ range (coordMatrix ρ K), ∀ B ∈ range (coordMatrix ρ K),
      ∀ ω ∈ M.states K, localPair A B ω ∈ M.states K := by
  intro A hA B hB ω hω
  obtain ⟨T, hT, he⟩ := h.local_mem A hA B hB
  rw [← he]
  exact (pairGroup_preserves _ _ K M.inside M.action hT).subset (mem_image_of_mem _ hω)

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem Coordinates.three_of_spread (h : Coordinates M K)
    (hs : ∀ hn : Even n, 4 ≤ n → Spread.PoleTurnsSpreadAt n hn) :
    n + 1 = 3 :=
  Spread.bit_has_three_dimensions_of_spread_pairs hs _ _ h.group
    (fun A ha B hb _ _ => h.local_closed A ha B hb) h.products h.shared (StateCount.K F)
    (count_multiplies F M.tables) (count_increases F M.faces) h.count

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem Coordinates.three (h : Coordinates M K) (hTT : TurnsFromTransitivity) :
    n + 1 = 3 :=
  h.three_of_spread (Spread.spread_input_of_turnsFromTransitivity hTT)

variable (M)

include M in
/-- Supply the dimension match and all pair hypotheses to the existing Bloch theorem. -/
theorem bit_is_the_bloch_ball_of_model (hTT : TurnsFromTransitivity) :
    Module.finrank ℝ V = 3 ∧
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
  obtain ⟨n, K, h⟩ := model_meets_pair_hypotheses M
  exact ⟨h.dim.trans (h.three hTT),
    QubitFromPairs.bit_is_the_bloch_ball_of_pairs ρ M.cont S M.compact M.convex M.inside
      M.stable (PurePaths.transitive ρ M.paths) M.unique hTT _ _ h.group
      (fun A ha B hb _ _ => h.local_closed A ha B hb) h.products h.shared (StateCount.K F)
      (count_multiplies F M.tables) (count_increases F M.faces) h.count h.dim⟩

/-- The actual action contains every pair of rotations. The center, invariant
form, transitivity on pair states and classical gates remain separate issues. -/
theorem pair_step_inputs_of_model
    (hs : ∀ n, ∀ hn : Even n, 4 ≤ n → Spread.PoleTurnsSpreadAt n hn) :
    ∃ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K ∧
      Convex ℝ (M.states K) ∧ Nonneg (M.states K) ∧ SharedIsBit (M.states K) ∧
      (pole 2, pole 2, vecMulVec (pole 2) (pole 2)) ∈ M.states K ∧
      (-pole 2, -pole 2, vecMulVec (-pole 2) (-pole 2)) ∈ M.states K ∧
      (∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree,
        ∃ T ∈ M.changes K, ∀ ω, T ω = localPair A B ω) ∧
      ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree,
        ∀ ω ∈ M.states K, localPair A B ω ∈ M.states K := by
  obtain ⟨n, K, h⟩ := model_meets_pair_hypotheses M
  have hd := h.three_of_spread (hs n)
  have hn : n = 2 := by omega
  subst n
  have hs := SphereThree.rotationsThree_subset h.group
  have hp : pole 2 ∈ unitBall 2 := pole_dotProduct_pole.le
  have hm : -pole 2 ∈ unitBall 2 := by
    change (-pole 2) ⬝ᵥ (-pole 2) ≤ 1
    rw [neg_dotProduct_neg, pole_dotProduct_pole]
  exact ⟨K, h, pairStates_convex _ _ _, weight_nonneg_of_products h.products, h.shared,
    h.prepared _ hp _ hp, h.prepared _ hm _ hm,
    fun A ha B hb => h.local_mem A (hs ha) B (hs hb),
    fun A ha B hb => h.local_closed A (hs ha) B (hs hb)⟩

end

end FromAxioms.QubitFromModel
