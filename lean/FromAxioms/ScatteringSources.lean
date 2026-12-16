import FromAxioms.ExternalFactorization
import FromAxioms.PhysicalConsequences
import FromAxioms.PhotonSource

/-!
# Scattering amplitudes and static channel tests

Separate the existence of a solution for an already specified process
from the identification of a measured amplitude. A25 observes a tail.
It does not specify which channel carries the tail.
-/
namespace FromAxioms.ScatteringSources
noncomputable section
open Filter Topology SourceNode PhysicalConsequences PhysicalInputs Forces

section Scattering
open SoftShell TreePoles
variable {ι : Type*} [Fintype ι] {X : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
  [∀ i, CompleteSpace (X i)] {u : ∀ i, X i} {j : ℕ} {e : V}
  (B : Process u j e)

def amplitude (t : ℝ) : ℂ :=
  B.hard.K t (1,fun i => t⁻¹ • (B.leg i).numerator t)

theorem observed_iff (A : ℝ → ℂ) :
    B.Observed A ↔ A =ᶠ[𝓝[>] (0:ℝ)] amplitude B := by
  constructor
  · intro h
    filter_upwards [B.solve,h] with t ht ht'
    exact (ht _).mp ht'
  · intro h
    filter_upwards [B.solve,h] with t ht ht'
    exact (ht _).mpr ht'

theorem prediction : B.Observed (amplitude B) ∧
    ¬ B.Observed (fun t => amplitude B t + 1) := by
  refine ⟨(observed_iff B _).mpr .rfl,fun h => ?_⟩
  obtain ⟨t,ht⟩ := ((observed_iff B _).mp h).exists
  simp at ht

end Scattering

section Channel
variable {P S ι : Type*} (T : StaticTest P S) (g : ι → ℝ)

theorem static_iff (a25 : A25 T) : StaticResponse T g ↔ HasSource g := by
  refine ⟨has_source T g a25,?_⟩
  rintro ⟨i,hi⟩ h
  exact (hi (h i)).elim

/-- A finite response expansion with no term independent of the
coupling supplies the needed physical link, even if coefficients
depend on separation and on all the other species. -/
theorem response_of_sum [Fintype ι] (k : ℝ → ι → ℝ)
    (law : ∀ᶠ r in atTop, T.bare T.pair r = ∑ i, g i * k r i) :
    StaticResponse T g := by
  intro h
  filter_upwards [law] with r hr
  simp [hr,h]

theorem uncoupled (a25 : A25 T) :
    ¬ StaticResponse T (fun _ : Unit => (0:ℝ)) := by
  rw [static_iff _ _ a25]
  rintro ⟨i,h⟩
  exact h rfl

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

theorem independent_tests :
    PhotonSource.physics 1 ∧
    (ConnectedSpecies (fun _ _ : Bool => True) ∧
      ¬ CollisionTests (fun i : Bool => if i then 1 else 0) (fun _ _ => True)) ∧
    (CollisionTests (fun _ : Bool => 1) (· = ·) ∧ ¬ ConnectedSpecies (@Eq Bool)) := by
  refine ⟨PhotonSource.light_mode_undetermined.2.1,⟨fun _ _ => .rel _ _ trivial,?_⟩,
    (tests_iff _ _).mpr (fun _ _ _ => rfl),?_⟩
  · intro h
    exact one_ne_zero ((tests_iff _ _).mp h true false trivial)
  · intro h
    exact ((connected_iff _).mp h (fun i => i = true) (by intros; subst_vars; rfl)
      true false).mp rfl |> Bool.false_ne_true

end Channel
end
end FromAxioms.ScatteringSources
