import math.WeightedReachability
import physics.AffineControlCharts
import math.SeparateLabs

namespace Theory.WeightedReachability
noncomputable section
open Set StateCount Apart ModelOperations Axioms AffineControlCharts

variable {A : StateCount.System} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set W}

variable (C : WeightedChart A K)

variable {G I : Type*} [Group G] {O : Operations V} {ρ : G →* (V →L[ℝ] V)}
    (e : A.Space ≃ₗ[ℝ] V) (present : O.states = e '' base (weight C))
    (allowed : ∀ g, (ρ g).toLinearMap ∈ O.changes)

variable [FiniteDimensional ℝ W]

def model (present : O.states = e '' base (weight C))
    (allowed : ∀ g, (ρ g).toLinearMap ∈ O.changes) (hi : (interior K).Nonempty) :
    Chart O ρ K where
  read := ((read C).comp e.symm.toLinearMap).toAffineMap
  mix := by
    rw [A1,present]
    exact (base_convex _).linear_image e.toLinearMap
  separate := by
    rw [present]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    change read C (e.symm (e x)) = read C (e.symm (e y)) at he
    rw [e.symm_apply_apply,e.symm_apply_apply] at he
    exact congrArg e (separates C hx hy he)
  image := by
    rw [present,image_image]
    refine Eq.trans ?_ (normalized C)
    exact image_congr fun x _ => congrArg (read C) (e.symm_apply_apply x)
  reduced := by
    have hv := (base_convex (weight C)).linear_image (read C)
    rw [normalized] at hv
    exact hv.interior_nonempty_iff_affineSpan_eq_top.mp hi
  allowed := allowed

variable [FiniteDimensional ℝ V]

/-- The normalized state span and the affine inverse are consequences
of the weighted model. No transitivity hypothesis is used beyond PureTransport. -/
theorem reachability (hi : (interior K).Nonempty)
    (a11 : PureTransport ρ O.states) :
    let M := model C e present allowed hi
    BijOn M.read (O.states.extremePoints ℝ) (K.extremePoints ℝ) ∧
    (∀ u v : range ρ, ∀ p : Path (M.realize u) (M.realize v),
      (∀ t, p t ∈ range M.realize) → ∃! q : Path u v, ∀ t, M.realize (q t) = p t) ∧
    M.Transitive :=
  (model C e present allowed hi).given_pure_state_reachability (spans C e present) a11
end
end Theory.WeightedReachability
