import FromAxioms.Laboratory
import FromAxioms.OperationalRegisters
import FromAxioms.OmitOutcome

/-!
# Reconstruction in a calibrated finite model

These lemmas work with assembled subspace and circuit data. The public
source-level construction builds test mixtures and extension of tests before
calling the assembled result. Exact tests and full paths require additional
model hypotheses.
-/
namespace FromAxioms.Reconstruction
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

variable (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S)
  (h1 : FiniteShape S) (mix : Convex ℝ S)
  (cont : ∀ v, Continuous fun g => ρ g v) (stable : ∀ g, ρ g '' S ⊆ S)
  (h4 : PurePaths ρ S) (h5 : Laboratory.ExactBitTests L C) (one : Single L C)
  (faces : ∀ m, 1 ≤ m → ProperFace (F m) (F (m+1)))
  (same : PairFaceIsBit C (Laboratory.pair L)) (action : PairAction C (Laboratory.pair L) H)
  (locality : LocalChanges C (Laboratory.pair L) h1.2 action ρ)

local notation "M₀" => counted L C h1 mix cont stable h4 h5 one faces same action locality

/-- Physical devices act on the weight-one preparations of these laboratories.
The effects are fixed by the tests already used in tomography. -/
structure Dynamics {F : ℕ → StateCount.System} {T : Laboratory.Tomography F} (L : Labs T) where
  changes : ∀ n, Submonoid (Module.End ℝ (F n).Space)
  onto : ∀ n, ∀ g ∈ changes n,
    ⇑g '' Apart.base (L.tests n).weight = Apart.base (L.tests n).weight

def observed {F : ℕ → StateCount.System} {T : Laboratory.Tomography F} {L : Labs T}
    (D : Dynamics L) : Family F := fun n =>
  { states := Apart.base (L.tests n).weight
    changes := D.changes n
    effects := (L.tests n).tests
    onto := D.onto n
    valid := fun f hf x hx =>
      ⟨(L.tests n).valid f hf x hx.1, ((L.tests n).upper hf hx.1).trans_eq hx.2⟩ }

/-- At every size the reconstructed preparations are precisely the normalized
members of the original cone, and the effects are the original tests. -/
theorem same_experiments (D : Dynamics L) (n : ℕ) :
    (observed D n).states = {x ∈ (F n).cone | (L.tests n).total x = 1} ∧
    (observed D n).effects = (L.tests n).tests := ⟨rfl,rfl⟩

end
end FromAxioms.Reconstruction
