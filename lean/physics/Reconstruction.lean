import math.Reconstruction
import math.Laboratory
import physics.OperationalRegisters

namespace Theory.Reconstruction
open Matrix StateCount ThreeDimensions Turns TwoBits PairTables PairFromModel
open QubitFromModel ManyTables QuantumTheory ModelOperations OperationalRegisters
open Laboratory BitCoords Symmetries
noncomputable section

variable {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V} (O : Family F)

/-- The same register works for every smaller level count. -/
theorem assemble (M : Model ρ S F H) (h3 : OmitOutcome.FullSubspaces O)
    (extend : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      QuantumLinks.PairPaths (M.states K) (M.changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K → Wiring M O K) :
    Module.finrank ℝ V = 3 ∧ ∀ N, 1 ≤ N → Reconstructed O N := by
  obtain ⟨n,K,hk⟩ := model_meets_pair_hypotheses M
  have hn : n = 2 := Nat.succ.inj (hk.three SphereRecovery.turns_from_transitivity)
  subst n
  obtain ⟨b,hb⟩ := from_pair M O hk (extend K hk) (paths K hk) (wire K hk)
  refine ⟨hk.dim,fun N hN => ?_⟩
  have hm : N < size N := by
    have := (N+1).lt_two_pow_self
    unfold size
    omega
  exact OmitOutcome.from_larger O h3 hN hm (number N) (hb N hN)

end
end Theory.Reconstruction
