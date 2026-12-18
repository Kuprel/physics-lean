import math.ChannelReadings
import physics.Axioms
import physics.ExperimentalConditions
import physics.ScatteringSources

open Theory.StaticExperiments

namespace Theory
noncomputable section
open Axioms ExperimentalConditions PhysicalConsequences PhysicalInputs Forces QEDScattering
  Filter Set Topology Matrix

variable {P S ι : Type*} {T : StaticTest P S} {g : ι → ℝ} {meet : ι → ι → Prop}

namespace ChannelReadings

/-- The shield inequality passes to limits without dividing by a
possibly vanishing or signed bare acceleration. -/
theorem static_response (shield : E4 T) (isolate : E15 T g) :
    StaticResponse T g := by
  obtain ⟨η,hη,bound⟩ := shield
  intro zero
  filter_upwards [isolate,eventually_gt_atTop (clearance T)] with r hr far
  obtain ⟨s,k,hs⟩ := hr
  let C := {y : ℝ | η * (T.bare T.pair r)^2 ≤ T.bare T.pair r * y}
  have hc : IsClosed C := isClosed_le continuous_const (continuous_const.mul continuous_id)
  have sub : (fun b => T.screened T.pair b r) '' {b | T.admissible T.pair b r} ⊆ C := by
    rintro _ ⟨b,hb,rfl⟩
    exact bound b r far hb
  have h : η * (T.bare T.pair r)^2 ≤ T.bare T.pair r * (∑ i ∈ s, g i * k i) :=
    closure_minimal sub hc hs
  by_contra nz
  exact (mul_pos hη (sq_pos_of_ne_zero nz)).not_ge (by simpa [zero] using h)

theorem nonzero (power : E3 T) (shield : E4 T) (isolate : E15 T g) :
    HasSource g :=
  has_source T g power (static_response shield isolate)
end ChannelReadings

open ChannelReadings

namespace ChannelReadings
variable {p : Bool → ι × ι → ℝ → ℝ}

/-- A22 identifies the two records. A single nonzero transverse transfer
then suffices for all polarizations in the collision test. -/
theorem collision_tests (same : A22 p) (data : E16 g meet p) :
    CollisionTests g meet :=
  fun i j link => all_tests (funext (same true false (i,j))) (data i j link)

/-- Connectivity is still an independent requirement. -/
theorem universal (power : E3 T) (shield : E4 T) (isolate : E15 T g)
    (same : A22 p) (data : E16 g meet p) (connected : ConnectedSpecies meet) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i, g i = c :=
  universal_on_connected_species g (nonzero power shield isolate) meet connected
    (collision_tests same data)

/-- A nonzero inverse-square signal and an actual deflected link can
satisfy the new clauses together. The two labels denote distinct species. -/
theorem example_pair :
    let g : Bool → ℝ := fun _ => 1
    let p : Bool → Bool × Bool → ℝ → ℝ := fun _ _ _ => 1/2
    E3 PhotonSource.pair ∧ E4 PhotonSource.pair ∧ E15 PhotonSource.pair g ∧
    A22 p ∧ E16 g (fun i j => i ≠ j) p := by
  refine ⟨PhotonSource.neutral_pair.2.2.1,PhotonSource.neutral_pair.2.2.2,?_,
    fun _ _ _ _ => rfl,?_⟩
  · filter_upwards with r
    refine ⟨{true},fun _ => r⁻¹ ^ 2,subset_closure ?_⟩
    exact ⟨(),trivial,by simp [PhotonSource.pair]⟩
  · intro i j _
    exact (contrast_same_iff _ _ (fun _ => 1/2)).mpr rfl
end ChannelReadings
end
end Theory
