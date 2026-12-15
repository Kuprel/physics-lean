import FromAxioms.SwapCnot

/-!
# The pair state space in a counted model

Use the image of the model action throughout. Face extension and reachability
of extreme states are additional operational assumptions.
-/

namespace FromAxioms.PairFromModel
open Matrix ThreeDimensions Turns TwoBits PairCenter PairTables Set QubitFromModel
open scoped Matrix.Norms.Elementwise
noncomputable section

abbrev Changes := Subgroup (Pair 2 ≃ᵃ[ℝ] Pair 2)

def maps (D : Changes) : Set (Pair 2 → Pair 2) :=
  {g | ∃ T ∈ D, ⇑T = g}

def linearMaps (D : Changes) : Set (Pair 2 →ₗ[ℝ] Pair 2) :=
  {g | ⇑g ∈ maps D}

local notation "pp" => SwapCnot.prodState (pole 2) (pole 2)

def Reaches (S : Set (Pair 2)) (D : Changes) : Prop :=
  ∀ w ∈ S.extremePoints ℝ, ∃ T ∈ D, T pp = w

theorem pair_of_changes {S : Set (Pair 2)} {D : Changes}
    (hc : Convex ℝ S) (hn : Nonneg S) (hp : Products S) (hb : SharedIsBit S)
    (hg : ∀ T ∈ D, T '' S = S)
    (hl : ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree,
      ∃ T ∈ D, ∀ w, T w = localPair A B w)
    (he : SwapCnot.Extends S (linearMaps D)) (ht : Reaches S D) :
    S = qubitPairs ∨ localPair 1 (aboutPole !![1, 0; 0, -1]) '' S = qubitPairs := by
  have hf := symmetry_fixes_zero hc hp hn (by
    intro A ha B hb
    obtain ⟨T,hT,h⟩ := hl A ha B hb
    exact ⟨T,hg T hT,h⟩)
  obtain ⟨B, -, hpos, hinv⟩ := invariant_form (compact_closure hn)
    ((interior_products hc hp).mono (interior_mono subset_closure)) hf
  have hl' : ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree, localPair A B ∈ linearMaps D := by
    intro A ha B hb
    obtain ⟨T,hT,h⟩ := hl A ha B hb
    exact ⟨T,hT,funext h⟩
  have hg' : ∀ g ∈ maps D, g '' S = S := by rintro _ ⟨T,hT,rfl⟩; exact hg T hT
  have h0 : pole 2 ∈ unitBall 2 := pole_dotProduct_pole.le
  refine PairStates.pair_is_two_qubits hc hn hb (hp _ h0 _ h0) (maps D) ?_ ?_ hg' B
    hpos ?_ hl' (SwapCnot.swapAndCnot_of_extension hn hp (fun _ h => hg' _ h) hl' he) ?_
  · rintro _ ⟨T,_,rfl⟩
    exact ⟨T.toAffineMap,rfl⟩
  · rintro _ ⟨T,hT,rfl⟩
    exact hf ⟨T,preserves_closure (hg T hT)⟩
  · rintro _ ⟨T,hT,rfl⟩
    exact hinv ⟨T,preserves_closure (hg T hT)⟩
  · intro w hw
    obtain ⟨T,hT,h⟩ := ht w hw
    exact ⟨T,⟨T,hT,rfl⟩,h⟩

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  {F : ℕ → StateCount.System} (M : Model ρ S F H)

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem pair_of_coordinates {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)} (h : Coordinates M K)
    (he : SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (ht : Reaches (M.states K) (M.changes K)) :
    M.states K = qubitPairs ∨
      localPair 1 (aboutPole !![1, 0; 0, -1]) '' M.states K = qubitPairs := by
  have hs := SphereThree.rotationsThree_subset h.group
  exact pair_of_changes (pairStates_convex _ _ _) (weight_nonneg_of_products h.products)
    h.prepared h.shared (fun _ hT => pairGroup_preserves _ _ K M.inside M.action hT)
    (fun A ha B hb => h.local_mem A (hs ha) B (hs hb)) he ht

theorem pair_is_two_qubits_of_model
    (hs : ∀ n, ∀ hn : Even n, 4 ≤ n → Spread.PoleTurnsSpreadAt n hn)
    (he : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (ht : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K → Reaches (M.states K) (M.changes K)) :
    ∃ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K ∧ (M.states K = qubitPairs ∨
      localPair 1 (aboutPole !![1, 0; 0, -1]) '' M.states K = qubitPairs) := by
  obtain ⟨K,h,_⟩ := pair_step_inputs_of_model M hs
  exact ⟨K,h,pair_of_coordinates M h (he K h) (ht K h)⟩

end
end FromAxioms.PairFromModel
