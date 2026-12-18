import math.QuantumLinks
import math.FiniteCounts
import physics.PureReachability

open Theory.OperationalProperties

/-!
# PureTransport and the path condition used by the pair theorem

PairPaths requires pointwise continuous paths of affine actions. These
paths follow from PureTransport on the measured pair group. The weaker
sectorwise rule permits an identity-only group.
-/
namespace Theory.SectorPaths
noncomputable section
open scoped Matrix.Norms.Elementwise
open Set Axioms ThreeDimensions QuantumLinks PairFromModel

variable {G I : Type*} [Group G] (ρ : G →* (Pair 2 →L[ℝ] Pair 2))
    {P : Set (Pair 2)} {D : Changes}

theorem pair_paths (a11 : PureTransport ρ P)
    (available : ∀ g, (PureReachability.equiv ρ ⟨ρ g,g,rfl⟩).toAffineEquiv ∈ D) :
    PairPaths P D := by
  intro x hx y hy
  obtain ⟨u,⟨p⟩,eq⟩ := a11 x hx y hy
  let f := fun t => (PureReachability.equiv ρ (p t)).toAffineEquiv
  refine ⟨f,?_,?_,?_,?_⟩
  · unfold f
    rw [p.source]
    exact AffineEquiv.ext (fun _ => rfl)
  · intro t
    have h (v : range ρ) : (PureReachability.equiv ρ v).toAffineEquiv ∈ D := by
      obtain ⟨_,g,rfl⟩ := v
      exact available g
    exact h _
  · intro z _
    exact (continuous_subtype_val.comp p.continuous).clm_apply (continuous_const (y := z))
  · unfold f
    rw [p.target]
    exact eq

/-- Equality of labels is essential. This example works for every
pair state set containing at least two extreme preparations. -/
theorem separated {x y : Pair 2} (hx : x ∈ P.extremePoints ℝ)
    (hy : y ∈ P.extremePoints ℝ) (hne : x ≠ y) :
    ClosedControls (1 : Unit →* (Pair 2 →L[ℝ] Pair 2)) ∧
    Sectorwise (1 : Unit →* (Pair 2 →L[ℝ] Pair 2)) P id ∧ ¬ PairPaths P ⊥ := by
  refine ⟨(Set.finite_range _).isClosed,fun _ _ _ _ he => ⟨_,Joined.refl _,he⟩,?_⟩
  intro paths
  obtain ⟨f,_,mem,_,eq⟩ := paths x hx y hy
  rw [show f 1 = 1 from Subgroup.mem_bot.mp (mem 1)] at eq
  exact hne eq

end
end Theory.SectorPaths
