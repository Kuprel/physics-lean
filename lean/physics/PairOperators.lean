import math.PairObservations
import math.PairOperators
import physics.SectorPaths
import physics.PairExtensions
import physics.LocalTableActions
import physics.TestExtension
import math.ObservedTests

namespace Theory.PairOperators
noncomputable section
open Set StateCount PairTables PairFromModel ThreeDimensions TwoBits PairCenter
open QubitFromModel Axioms Laboratory Reconstruction
open scoped Matrix.Norms.Elementwise

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [Group H]
    {ρ : G →* (V →L[ℝ] V)} {S : Set V} {F : ℕ → StateCount.System}
    (M : Model ρ S F H) {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)} (hk : Coordinates M K)

variable {P : Set (Pair 2)} {D : Changes}

/-- The abstract group need not even carry a topology. In a centered
chart, the pointwise path criterion recovers A13 in operator norm. -/
theorem paths_iff (hp : Products P) (acts : ∀ g : D, ∀ z, linear D g z = g.val z) :
    PureTransport (linear D) P ↔ QuantumLinks.PairPaths P D := by
  constructor
  · intro h
    apply SectorPaths.pair_paths _ h
    intro g
    have eq : (PureReachability.equiv (linear D) ⟨_,mem_range_self g⟩).toAffineEquiv = g.val :=
      AffineEquiv.ext (acts g)
    exact (congrArg (fun a => a ∈ D) eq).mpr g.property
  · intro h x hx y hy
    obtain ⟨Q,_,pure,sp⟩ := probes
    obtain ⟨f,start,mem,c,tgt⟩ := h x hx y hy
    have cont (z) (hz : z ∈ (Q : Set (Pair 2))) : Continuous fun t => f t z := by
      obtain ⟨a,b,ha,hb,rfl⟩ := pure z hz
      exact c _ (hp a ha.le b hb.le)
    obtain ⟨u,q,eq⟩ := lift sp acts f start mem cont
    exact ⟨u,⟨q⟩,by rw [← q.target]; exact (eq 1 x).trans tgt⟩

/-- The reference point is fixed by the chart, before any path is chosen. -/
def FromPole (P : Set (Pair 2)) (D : Changes) : Prop :=
  ∀ y ∈ P.extremePoints ℝ, A13 (linear D) (SwapCnot.prodState (pole 2) (pole 2)) y

include hk in
theorem from_pole (motion : FromPole (M.states K) (M.changes K)) :
    PureTransport (linear (M.changes K)) (M.states K) := by
  have pure := QuantumLinks.double_pole_extreme
    (weight_nonneg_of_products hk.products) hk.prepared
  exact (SectorPaths.reference_iff (linear (M.changes K)) pure).mpr motion

include hk in
theorem paths (motion : FromPole (M.states K) (M.changes K)) :
    QuantumLinks.PairPaths (M.states K) (M.changes K) :=
  (paths_iff hk.prepared (evaluation M hk)).mp (from_pole M hk motion)

include hk in
/-- Starting at the double pole, check observable paths on just fifteen
pure products. This is equivalent to full A13 on the measured pair. -/
theorem finite_transport :
    ∃ Q : Finset (Pair 2), Q.card = 15 ∧ (∀ z ∈ Q, PureProduct z) ∧
      (FromPole (M.states K) (M.changes K) ↔
        ProbePaths (M.states K) (M.changes K) Q) := by
  obtain ⟨Q,nq,pq,eq⟩ := finite_paths hk.prepared (evaluation M hk)
  have pole_mem := QuantumLinks.double_pole_extreme
    (weight_nonneg_of_products hk.products) hk.prepared
  exact ⟨Q,nq,pq,(SectorPaths.reference_iff _ pole_mem).symm.trans
    ((paths_iff hk.prepared (evaluation M hk)).trans eq.symm)⟩

end
end Theory.PairOperators
