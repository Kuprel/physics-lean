import math.ControlAssumptions

/-! # Invariant labels and pure-state orbits -/

namespace Theory.ControlAssumptions
open Set
variable {V G I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G]
  (ρ : G →* (V →L[ℝ] V)) {S : Set V}

/-- The states obtainable from a given state by the specified group action. -/
def controlOrbit (x : V) : Set V := range fun g => ρ g x

theorem controlOrbit_apply (g : G) (x : V) : controlOrbit ρ (ρ g x) = controlOrbit ρ x := by
  ext y
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k*g,by change ρ (k*g) x = ρ k (ρ g x); rw [map_mul]; rfl⟩
  · rintro ⟨k,rfl⟩
    refine ⟨k*g⁻¹,?_⟩
    change (ρ (k*g⁻¹) * ρ g) x = ρ k x
    rw [← map_mul, inv_mul_cancel_right]

/-- Transitivity on pure states suffices. The transport need not be continuous. -/
theorem single_of_invariant
    (move : ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, ∃ g, ρ g x = y)
    (label : V → I) (invariant : ∀ g x, label (ρ g x) = label x) :
    Single S label := by
  intro x hx y hy
  obtain ⟨g,rfl⟩ := move x hx y hy
  exact (invariant g x).symm

/-- Equality of the orbit labels and transitivity are equivalent. -/
theorem single_orbit_iff : Single S (controlOrbit ρ) ↔
    ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, ∃ g, ρ g x = y := by
  constructor
  · intro same x hx y hy
    change y ∈ controlOrbit ρ x
    rw [same x hx y hy]
    exact ⟨1,by change ρ 1 y = y; rw [map_one]; rfl⟩
  · intro move
    exact single_of_invariant ρ move _ (controlOrbit_apply ρ)

/-- The equality for arbitrary labels follows exactly in the degenerate case. -/
theorem every_label_iff :
    (∀ label : V → V, Single S label) ↔ (S.extremePoints ℝ).Subsingleton :=
  ⟨fun all _ hx _ hy => all id _ hx _ hy, fun h label _ hx _ hy => congrArg label (h hx hy)⟩
end Theory.ControlAssumptions
