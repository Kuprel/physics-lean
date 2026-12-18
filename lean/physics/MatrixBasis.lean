import math.MatrixBasis
import physics.DeviceExample

namespace Theory.MatrixBasis
open Matrix QuantumCone QuantumOperations StateAutomorphisms KadisonWigner
open UnitaryActions ManyTables QuantumSystems
open scoped Kronecker TensorProduct
noncomputable section

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

variable {s : Bool} {f : Space n ≃ₗ[ℝ] Space n}

open QuantumPairExample OperationalRegisters

/-- Binary readout and independent gates survive the same change of
basis on all sites, with no enlargement of the operations. -/
theorem devices {b : Space 2 ≃ₗ[ℝ] Space 2} (hb : BasisChange s b) :
    Devices model.tables (uniform b) pairChanges standard family := by
  have old := DeviceExample.devices
  refine ⟨?_,?_,old.circuits,?_,old.idle⟩
  · intro m hm
    rw [old.states m hm]
    ext x
    apply and_congr_right
    intro _
    change (matrix model.tables QuantumExample.sites m x).trace.re = 1 ↔ _
    rw [QuantumExample.numbered,chart_trace]
    change _ ↔ (chart (number m) (assemble model.tables (uniform b) m x)).trace.re = 1
    rw [chart_trace,(assembly hb m).trace]
  · intro m hm p hp
    obtain ⟨e,he,eq⟩ := old.read m hm p hp
    let B := assemble model.tables (uniform b) m
    have map : Set.MapsTo B (family (size m)).states (family (size m)).states :=
      fun x hx => (assembly hb m).states.subset ⟨x,hx,rfl⟩
    refine ⟨e ∘ₗ B.toLinearMap,fun x hx => (family _).valid e he (map hx),fun x hx => ?_⟩
    simp only [in_standard]
    exact eq _ (map hx)
  · intro m hm j hj R hr
    obtain ⟨g,hg,eq⟩ := old.pair m hm j hj R hr
    obtain ⟨k,hk,ek⟩ := (assembly hb m).pull hg
    refine ⟨k,hk,fun a ha A hA e x hx => ?_⟩
    rw [in_standard] at hx ⊢
    rw [ek]
    exact eq a ha A hA e _ hx
end
end Theory.MatrixBasis
