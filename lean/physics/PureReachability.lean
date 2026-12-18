import math.PureReachability
import physics.BitGeometry

namespace Theory.PureReachability
noncomputable section
open Set Symmetries Axioms

variable {V G I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G]
  (ρ : G →* (V →L[ℝ] V)) {S : Set V} (stable : ∀ g, ρ g '' S = S)

variable [FiniteDimensional ℝ V]

theorem sector (a11 : PureTransport ρ S)
    {x y : V} (hx : x ∈ S.extremePoints ℝ) (hy : y ∈ S.extremePoints ℝ) :
    ∃ g : Symmetry S, g.val x = y ∧
      ∃ p : Path 1 g, ∀ t, p t ∈ range (realize ρ stable) := by
  obtain ⟨u,⟨p⟩,hu⟩ := a11 x hx y hy
  refine ⟨realize ρ stable u,hu,?_⟩
  rw [← realize_one ρ stable]
  exact ⟨p.map (continuous_realize ρ stable),fun t => ⟨p t,rfl⟩⟩

/-- Apply the result directly to a state set cut out by an affine
chart. This includes dimension reduction by redundant test removal. -/
theorem chart_sector {W : Type*} [AddCommGroup W] [Module ℝ W]
    (a : W →ᵃ[ℝ] V) {K : Set W} (mix : Convex ℝ K) (faithful : InjOn a K)
    (agree : a '' K = S) (a11 : PureTransport ρ S)
    {x y : W} (hx : x ∈ K.extremePoints ℝ) (hy : y ∈ K.extremePoints ℝ) :
    ∃ g : Symmetry S, g.val (a x) = a y ∧
      ∃ p : Path 1 g, ∀ t, p t ∈ range (realize ρ stable) := by
  apply sector ρ stable a11
  · rw [← agree]
    exact (pure_iff a mix faithful hx.1).mp hx
  · rw [← agree]
    exact (pure_iff a mix faithful hy.1).mp hy

include stable in
/-- PureTransport supplies a path for every pure pair in the affine ball proof. -/
theorem transitive (a11 : PureTransport ρ S) :
    ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ,
      ∃ g : Symmetry S, Joined 1 g ∧ g.val x = y := by
  intro x hx y hy
  obtain ⟨g,hg,p,_⟩ := sector ρ stable a11 hx hy
  exact ⟨g,⟨p⟩,hg⟩

section Bit
open StateFromTests BitGeometry
variable {X B J T U : Type*} (E : Experiment X B J T U) {n : ℕ} (tests : Fin n → U)

theorem pure_bit (h1 : A1 (tables E)) (h7 : Axioms.BitCoordinates E tests) (b : B) :
    E.bit b ∈ (range E.bit).extremePoints ℝ ↔
    StateFromTests.coords E tests b ∈ (range (StateFromTests.coords E tests)).extremePoints ℝ := by
  have inj : InjOn (select tests) (range E.bit) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    exact congrArg E.bit (h7.1 e)
  rw [← BitGeometry.projection E tests]
  exact pure_iff (select tests).toAffineMap h1 inj (mem_range_self b)
end Bit
end
end Theory.PureReachability
