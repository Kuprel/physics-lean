import FromAxioms.RegisterModel
import FromAxioms.SphereRecovery

/-!
# Quantum theory in finite dimension

A single counted model supplies the bit, the pair and the tables. The
sphere classification fixes the dimension. An orientation is chosen for
the pair before using compatible local charts on larger registers. The
subspace and locality inputs below are stronger than mere dimension
counting. In particular the proof does not infer chart compatibility
from the pair disjunction.
-/
namespace FromAxioms.QuantumTheory
open Matrix StateCount ThreeDimensions Turns TwoBits PairTables PairFromModel
open QubitFromModel PairGates PairWigner PairGroup ManyTables ManyBitPauli
open RegisterModel ModelOperations SelectedLevels LevelFace
noncomputable section

abbrev Family (F : ℕ → System) := (k : ℕ) → Operations (F k).Space

variable {F : ℕ → System} {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  (M : Model ρ S F H) (O : Family F)

/-- Operational data in the common charts of a register. Each eligible
set of levels uses the same embedding for all of its tests and changes. -/
def RegisterInputs (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) (J : Chart) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ b : Sites F, Aligned M.chart K b ∧
    ConsistentTables M.tables b n (M.changes K) J (O (size n)) ∧
    ∀ N : ℕ, 1 ≤ N → N ≤ size n →
      ∃ (e : Fin N ↪ Bits (n+1)) (j : (F N).Space →ₗ[ℝ] (F (size n)).Space),
        LevelIdentification (O N) (O (size n)) (matrix M.tables b n) e j

/-- Extension and restriction of face changes are separate clauses.
The two inputs on the last two lines are asked only in coordinates that
pass the pair-state test. -/
structure Inputs : Prop where
  extend : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
    SwapCnot.Extends (M.states K) (linearMaps (M.changes K))
  reach : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K → Reaches (M.states K) (M.changes K)
  restrict : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
    ∀ J, Orientation J → ⇑J '' M.states K = qubitPairs → Restricts (M.changes K) J
  registers : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
    ∀ J, Orientation J → ⇑J '' M.states K = qubitPairs → RegisterInputs M O K J

def Reconstructed (N : ℕ) : Prop :=
  ∃ C : (F N).Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ, Identifies (O N) C

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem from_registers {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)} {J : Chart}
    (hk : ⇑K '' S = unitBall 2) (hd : Exact (M.changes K) J)
    (hr : RegisterInputs M O K J) (N : ℕ) (hN : 1 ≤ N) : Reconstructed O N := by
  obtain ⟨b,hb,hc,hl⟩ := hr N hN
  have hle : N ≤ size N := by
    have := (N+1).lt_two_pow_self
    unfold size
    omega
  obtain ⟨e,j,he⟩ := hl N hN hle
  have hreg := register hN (zero_site hk hb) hd hc
  exact ⟨_,identify hreg he⟩

/-- For every positive number of levels there is an affine identification
of the normalized states with all density matrices. The same map identifies
the changes in both directions with unitary conjugations on states and
the effects in both directions with the Born trace rule. -/
theorem quantum_theory_from_axioms (h : Inputs M O) :
    Module.finrank ℝ V = 3 ∧
    ∃ (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) (J : Chart), Coordinates M K ∧
      Orientation J ∧ ⇑J '' M.states K = qubitPairs ∧ Exact (M.changes K) J ∧
      ∀ N : ℕ, 1 ≤ N → Reconstructed O N := by
  obtain ⟨n,K,hk⟩ := model_meets_pair_hypotheses M
  have hn : n = 2 := Nat.succ.inj (hk.three SphereRecovery.turns_from_transitivity)
  subst n
  have hs := SphereThree.rotationsThree_subset hk.group
  obtain ⟨J,ho,hj,hd⟩ := group_of_changes (pairStates_convex _ _ _)
    (weight_nonneg_of_products hk.products) hk.prepared hk.shared
    (fun _ hT => pairGroup_preserves _ _ K M.inside M.action hT)
    (fun A ha B hb => hk.local_mem A (hs ha) B (hs hb))
    (h.extend K hk) (h.reach K hk) (h.restrict K hk)
  exact ⟨hk.dim,K,J,hk,ho,hj,hd,from_registers M O hk.ball hd (h.registers K hk J ho hj)⟩

end
end FromAxioms.QuantumTheory
