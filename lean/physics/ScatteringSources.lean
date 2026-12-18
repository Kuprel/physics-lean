import math.ScatteringSources
import physics.PhysicalConsequences
import physics.PhotonSource

open Theory.StaticExperiments

namespace Theory.ScatteringSources
noncomputable section
open Filter Topology ExperimentalConditions PhysicalConsequences PhysicalInputs Forces

section Channel
variable {P S ι : Type*} (T : StaticTest P S) (g : ι → ℝ)

theorem static_iff (power : E3 T) : StaticResponse T g ↔ HasSource g := by
  refine ⟨has_source T g power,?_⟩
  rintro ⟨i,hi⟩ h
  exact (hi (h i)).elim

theorem uncoupled (power : E3 T) :
    ¬ StaticResponse T (fun _ : Unit => (0:ℝ)) := by
  rw [static_iff _ _ power]
  rintro ⟨i,h⟩
  exact h rfl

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
end Theory.ScatteringSources
