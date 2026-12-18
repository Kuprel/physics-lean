import math.ExternalFactorization
import math.PhysicalConsequences
import math.PhotonSource

/-!
# Scattering amplitudes and static channel tests

Separate the existence of a solution for an already specified process
from the identification of a measured amplitude. The static test observes a tail.
It does not specify which channel carries the tail.
-/
namespace Theory.ScatteringSources
noncomputable section
open Filter Topology StaticExperiments PhysicalConsequences PhysicalInputs Forces

section Scattering
open SoftShell TreePoles
variable {ι : Type*} [Fintype ι] {X : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
  [∀ i, CompleteSpace (X i)] {u : ∀ i, X i} {j : ℕ} {e : V}
  (B : Process u j e)

def amplitude (t : ℝ) : ℂ :=
  B.hard.K t (1,fun i => t⁻¹ • (B.leg i).numerator t)

theorem observed_value {A : ℝ → ℂ} (h : B.Observed A) :
    A =ᶠ[𝓝[>] (0:ℝ)] amplitude B := by
  filter_upwards [B.signal_value,h] with t ht ht'
  exact ht _ ht'

theorem observed_iff (projected : B.Projected) (A : ℝ → ℂ) :
    B.Observed A ↔ A =ᶠ[𝓝[>] (0:ℝ)] amplitude B := by
  refine ⟨observed_value B,fun h => ?_⟩
  filter_upwards [B.solve projected,h] with t ht ht'
  exact (ht _).mpr ht'

theorem prediction (projected : B.Projected) : B.Observed (amplitude B) ∧
    ¬ B.Observed (fun t => amplitude B t + 1) := by
  refine ⟨(observed_iff B projected _).mpr .rfl,fun h => ?_⟩
  obtain ⟨t,ht⟩ := ((observed_iff B projected _).mp h).exists
  simp at ht
end Scattering

section Channel
variable {P S ι : Type*} (T : StaticTest P S) (g : ι → ℝ)

/-- A finite response expansion with no term independent of the
coupling supplies the needed physical link, even if coefficients
depend on separation and on all the other species. -/
theorem response_of_sum [Fintype ι] (k : ℝ → ι → ℝ)
    (law : ∀ᶠ r in atTop, T.bare T.pair r = ∑ i, g i * k r i) :
    StaticResponse T g := by
  intro h
  filter_upwards [law] with r hr
  simp [hr,h]

/-- The formal soft-factor test is existential in the kinematics.
Equality of the couplings permits one fixed nonzero deflection. -/
theorem collision_iff (a b : ℝ) : Collision a b ↔ a = b := by
  constructor
  · rintro ⟨E,F,k,θ,hE,hF,hk,hθ,h⟩
    exact (equivalence_principle_iff E F k θ a b hE hF hk hθ).mp
      ⟨h qUp (by simp),h qDown (by simp)⟩
  · intro eq
    have ht : Real.sin (Real.pi / 2) ≠ 0 := by simp
    have pair := (equivalence_principle_iff 1 1 1 (Real.pi / 2) a b
      one_pos one_pos one_ne_zero ht).mpr eq
    refine ⟨1,1,1,Real.pi / 2,one_pos,one_pos,one_ne_zero,ht,?_⟩
    intro q hq
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact pair.1
    · exact pair.2

theorem tests_iff (meet : ι → ι → Prop) :
    CollisionTests g meet ↔ ∀ i j, meet i j → g i = g j :=
  ⟨fun h i j m => (collision_iff _ _).mp (h i j m),
    fun h i j m => (collision_iff _ _).mpr (h i j m)⟩

theorem connected_iff (meet : ι → ι → Prop) :
    ConnectedSpecies meet ↔
      ∀ p : ι → Prop, (∀ i j, meet i j → (p i ↔ p j)) → ∀ i j, p i ↔ p j := by
  constructor
  · intro h p test i j
    induction h i j with
    | rel x y e => exact test x y e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  · intro h i j
    have each (x y : ι) (e : meet x y) :
        Relation.EqvGen meet i x ↔ Relation.EqvGen meet i y :=
      ⟨fun a => .trans _ _ _ a (.rel _ _ e),fun a => .trans _ _ _ a (.symm _ _ (.rel _ _ e))⟩
    exact (h (Relation.EqvGen meet i) each i j).mp (.refl _)
end Channel
end
end Theory.ScatteringSources
