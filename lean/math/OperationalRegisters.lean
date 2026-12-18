import math.StarGates
import math.LocalGates
import math.SiteAxes
import math.QuantumLinks
import math.RegisterModel
import math.FiniteCounts

/-!
# From a common pair chart to register universality

The same choice of orientation works for every unitary. Once two-site
actions are placed between a fixed site and the remaining sites, one
nonnegative coordinate suffices to identify the entire state set.
-/
namespace Theory.OperationalRegisters
open Matrix StateCount ThreeDimensions Turns TwoBits PairTables PairFromModel
open QubitFromModel PairGates PairWigner ManyTables ManyBitPauli QuantumTheory
open ModelOperations ManyBits StateAutomorphisms KadisonWigner RegisterModel
open LocalExperiments
open scoped ComplexOrder
noncomputable section

variable {F : ℕ → System} {T : Tables F} {b : Sites F}
  {D : Changes} {J : Chart} {O : Family F}

theorem universal (hd : ∀ U : Mat, Uᴴ * U = 1 → U ∈ available D J)
    (h0 : ∀ i, ∃ x ∈ (F 2).cone, (b i x).val = basisP (0 : Fin 2))
    {n : ℕ} (hn : 1 ≤ n) (states : (O (size n)).states = preparations T b n)
    (positive : ∀ x ∈ (O (size n)).states, 0 ≤ (matrix T b n x 0 0).re)
    (hub : LocalUse T b n D J (O (size n))) :
    ⇑(matrix T b n) '' (O (size n)).states = densities (Bits (n+1)) ∧
    AllGates (densities (Bits (n+1))) (changes (O (size n)) (matrix T b n)) := by
  have hg := laws (O (size n)) (matrix T b n) (matrix_injective T b n)
  exact states_of_pairs hn h0 states positive
    (StarGates.all_pairs hg 0 (first_gates hub hd))

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  (M : Model ρ S F H)

/-- Any admissible orientation gives the full unitary group. -/
theorem available_of_chart {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)} (hk : Coordinates M K)
    (he : SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (ho : Orientation J) (hj : ⇑J '' M.states K = qubitPairs) :
    ∀ U : Mat, Uᴴ * U = 1 → U ∈ available (M.changes K) J := by
  have hn := weight_nonneg_of_products hk.products
  have hs := SphereThree.rotationsThree_subset hk.group
  have hl : LocalRotations (M.changes K) :=
    fun A hA B hB => hk.local_mem A (hs hA) B (hs hB)
  have hg : ∀ T ∈ M.changes K, T '' M.states K = M.states K :=
    fun _ hT => pairGroup_preserves _ _ K M.inside M.action hT
  have hsc : PairLength.SwapAndCnot (linearMaps (M.changes K)) := by
    refine SwapCnot.swapAndCnot_of_extension hn hk.prepared ?_ ?_ he
    · rintro g ⟨T,hT,ht⟩
      rw [← ht]
      exact hg T hT
    · intro A hA B hB
      obtain ⟨T,hT,ht⟩ := hl A hA B hB
      exact ⟨T,hT,funext ht⟩
  exact fun _ => unitary_mem ho hj hl hg hsc

/-- Derive rather than posit a common chart for the pair states and
all two-site unitaries. -/
theorem universal_chart {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)} (hk : Coordinates M K)
    (he : SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (hp : QuantumLinks.PairPaths (M.states K) (M.changes K)) :
    ∃ J, Orientation J ∧ ⇑J '' M.states K = qubitPairs ∧
      ∀ U : Mat, Uᴴ * U = 1 → U ∈ available (M.changes K) J := by
  have hn := weight_nonneg_of_products hk.products
  have hr := QuantumLinks.reaches_of_paths hp hn hk.prepared
  obtain ⟨J,ho,hj⟩ := choose_chart (pair_of_coordinates M hk he hr)
  exact ⟨J,ho,hj,available_of_chart M hk he ho hj⟩
end
end Theory.OperationalRegisters
