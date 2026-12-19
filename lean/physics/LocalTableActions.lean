import math.IdlePorts
import math.LocalTableActions
import physics.OperationalConsequences
import math.JointTableSupport

namespace Theory.LocalTableActions
noncomputable section
open Axioms ModelOperations StateCount ManyTables Products
open scoped TensorProduct

variable {F : ℕ → StateCount.System} (T R : Tables F) (O : QuantumTheory.Family F)
local notation "V" => StateCount.System.Space (F 2)
local notation "W" => StateCount.System.Space (F 4)

theorem all_sizes :
    IdleExtensions T O ↔ (∀ n, Spectator.Idle T n (O (size n)) (O (size (n+1)))) ∧
      RightIdle T O := Iff.rfl

theorem both_ports (h : IdleExtensions T O) : First T O ∧ RightIdle T O :=
  ⟨h.1 0,h.2⟩

/-- A14 supplies the first port at width two. An available exchange
of the ports then supplies the other action in the original coordinates. -/
theorem second_of_swap (first : AppendIdle T O) {σ : Module.End ℝ W} (hs : σ ∈ (O 4).changes)
    (swap : ∀ z, table T (σ z) = TensorProduct.comm ℝ V V (table T z)) : LocalTableActions.RightIdle T O :=
  via_swap T O (first 0) hs swap

theorem readings (a2 : A2 (O 2)) (base : First T O) (right : RightIdle T O)
    {g h : Module.End ℝ V} (hg : g ∈ (O 2).changes) (hh : h ∈ (O 2).changes) :
    ∃ f ∈ (O 4).changes, ∀ e ∈ (O 2).effects, ∀ d ∈ (O 2).effects,
      e ∘ₗ g ∈ (O 2).effects ∧ d ∘ₗ h ∈ (O 2).effects ∧
      ∀ z, d (slice (table T (f z)) e) = (d ∘ₗ h) (slice (table T z) (e ∘ₗ g)) := by
  obtain ⟨f,hf,H⟩ := joint T O base right hg hh
  refine ⟨f,hf,fun e he d hd => ⟨a2 _ hg _ he,a2 _ hh _ hd,fun z => ?_⟩⟩
  rw [H,JointProducts.slice_map]
  rfl

theorem joint_of_idle_extensions (h : IdleExtensions T O) : Acts T O :=
  (characterization T O).mpr (both_ports T O h)

end
end Theory.LocalTableActions
