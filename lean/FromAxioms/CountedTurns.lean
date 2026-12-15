import FromAxioms.SphereCases
import FromAxioms.PairFromModel

/-!
# The sphere question needed for the counted pair

A remaining obstruction must occur in a counted dimension. Its group lacks
an axial symmetry. Even a subgroup rotating several identical blocks of
transverse coordinates would rule it out if the block size squared exceeds
the dimension of the ball. This test needs no identification of the group.
-/

namespace FromAxioms.CountedTurns
open Set Matrix ThreeDimensions Turns TwoBits QubitFromModel PairFromModel
noncomputable section

variable {n : ℕ}

def LargeBlocks (G : Set (Matrix (Coord n) (Coord n) ℝ)) : Prop :=
  ∃ (k m : ℕ) (e : Fin n ≃ Fin k × Fin m) (P : Matrix (Fin n) (Fin n) ℝ),
    3 ≤ m ∧ n + 1 < m * m ∧ Pᵀ * P = 1 ∧
    ∀ U ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, aboutPole (framedTurn e P U) ∈ G

/-- Only the nonaxial groups in dimensions 7, 15, 31, ... need this test. -/
def BlockInput : Prop :=
  ∀ (n r : ℕ), 3 ≤ r → n + 2 = 2 ^ r → Even n →
    ∀ G : Set (Matrix (Coord n) (Coord n) ℝ), TransitiveRotations G →
      aboutPole (-1) ∉ G → LargeBlocks G

theorem blocks_of_turns (ht : TurnsFromTransitivity) : BlockInput := by
  intro n _ _ _ hn G hg hna
  rcases ht n G hn hg with h | ⟨e,P,hp,hu⟩
  · exact (hna (h _ (by
      rw [mem_rotations_iff]
      simp [Matrix.det_neg, hn.neg_one_pow]))).elim
  have h6 : n = 6 := by simpa using Fintype.card_congr e
  refine ⟨2,3,e,P,by decide,by omega,hp,fun U hU => ?_⟩
  obtain ⟨hs,he⟩ := Spread.realify_blockTurn hU
  rw [framedTurn, ← he]
  exact hu _ hs

theorem blocks_of_nonaxial (h : SphereCases.NonaxialCases) : BlockInput :=
  blocks_of_turns (G2Form.turnsFromTransitivity_of_classification
    (SphereCases.classification_iff.mpr h))

theorem exceptional_blocks : LargeBlocks G2Form.stabilizer := by
  refine ⟨2,3,G2Form.idx,1,by decide,by decide,by simp,fun U hU => ?_⟩
  obtain ⟨hs,he⟩ := Spread.realify_blockTurn hU
  rw [framedTurn, ← he, Matrix.one_mul, transpose_one, Matrix.mul_one]
  exact G2Form.extend_mem hs

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  {F : ℕ → StateCount.System} {M : Model ρ S F H}

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem three_of_blocks {K : V ≃ᵃ[ℝ] (Coord n → ℝ)} (h : Coordinates M K)
    (hb : BlockInput) : n = 2 := by
  obtain ⟨hn,r,hr,he⟩ := Spread.even_of_bit_count (StateCount.K F)
    (StateCount.count_multiplies F M.tables) (StateCount.count_increases F M.faces)
    (n := n) h.count
  have h2 := two_le_of_bitGroup h.group
  by_cases hr3 : 3 ≤ r
  · have hn6 : 6 ≤ n := by
      have : 2 ^ 3 ≤ (2 : ℕ) ^ r := Nat.pow_le_pow_right (by decide) hr3
      omega
    obtain ⟨hc,hsub⟩ := h.group.core
    have hp := weight_nonneg_of_products h.products
    have hd := sharedBit_dimension h.shared
    by_cases ha : aboutPole (-1) ∈ closure (pathComponentIn (range (BitCoords.coordMatrix ρ K)) 1)
    · have hall := (SphereGroups.full_iff hn hc).mpr ha
      have hle := interacting_bits_force_three_dimensions _ hp (by
        intro R hR T hT
        rw [turn_eq_localPair]
        exact h.local_closed _ (hsub (hall.symm.subset (aboutPole_mem_rotations hR)))
          _ (hsub (hall.symm.subset (aboutPole_mem_rotations hT)))) hd
      omega
    obtain ⟨k,m,e,P,hm,hs,hP,hu⟩ := hb n r hr3 he hn _ hc ha
    have hle := blocks_bound (by omega) hp hd hm e hP (by
      intro R hR T hT
      rw [turn_eq_localPair]
      exact h.local_closed _ (hsub (hu _ hR)) _ (hsub (hu _ hT)))
    omega
  · have hr2 : r ≤ 2 := by omega
    interval_cases r <;> norm_num at he <;> omega

theorem pair_of_blocks (M : Model ρ S F H) (hb : BlockInput)
    (he : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (ht : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K → Reaches (M.states K) (M.changes K)) :
    ∃ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K ∧ (M.states K = qubitPairs ∨
      localPair 1 (aboutPole !![1, 0; 0, -1]) '' M.states K = qubitPairs) := by
  obtain ⟨n,K,h⟩ := model_meets_pair_hypotheses M
  obtain rfl := three_of_blocks h hb
  exact ⟨K,h,pair_of_coordinates M h (he K h) (ht K h)⟩

end
end FromAxioms.CountedTurns
