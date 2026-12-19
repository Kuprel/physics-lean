import math.RegisterReadout
import physics.RegisterCalibration
import physics.TestExtension
import math.ObservedTests

namespace Theory.RegisterReadout
noncomputable section
open StateCount ManyTables ManyBitPauli RegisterCalibration
open Laboratory Reconstruction WeightedReachability Axioms

variable {F : ℕ → StateCount.System} (T : Tables F) (b : Sites F) {n : ℕ}

local notation "E" => StateCount.System.Space (F (size n))
local notation "M" => Register (n+1)

theorem read (O : ModelOperations.Operations E) (C : E →ₗ[ℝ] M)
    (record : Axioms.A3 O C)
    (agree : Products T b (n := n) fun x =>
      ∀ i, (C x i i).re = (matrix T b n x i i).re) :
    Axioms.A3 O (matrix T b n) := by
  intro p hp
  obtain ⟨e,he,read⟩ := record p hp
  refine ⟨e,he,fun x hx => ?_⟩
  simp only [read x hx,diagonal T b C agree x]

variable {U : Tomography F} {L : Labs U} (D : Dynamics L)

/-- A2, A3 and the derived pair action supply the circuit and routing clauses. Neither
closure of the effects nor an extra test-mixture axiom occurs here. -/
theorem equipment (G : PairFromModel.Changes) (J : PairWigner.Chart)
    (C : ∀ n, (F (size n)).Space →ₗ[ℝ] Register (n+1))
    (norm : ∀ n, 1 ≤ n → ∀ x ∈ (observed D (size n)).states, ∑ i, (C n x i i).re = 1)
    (agree : ∀ n, 1 ≤ n → Products T b (n := n) fun x =>
      ∀ i, (C n x i i).re = (matrix T b n x i i).re)
    (a2 : ∀ n, 1 ≤ n → A2 (observed D (size n)))
    (a3 : ∀ n, 1 ≤ n → A3 (observed D (size n)) (C n))
    (pairAccess : IdlePlacement.PairAccess T (observed D) b G J) :
    MeasurementMixtures.Equipment T b G J (observed D) where
  states n hn := by
    have eq := total T b (L.tests (size n)).weight (C n) (norm n hn) (agree n hn)
    change Apart.base (L.tests (size n)).weight = _
    rw [Apart.base,ManyTables.preparations,eq]
  read n hn := read T b _ (C n) (a3 n hn) (agree n hn)
  before := a2
  pair := pairAccess
end
end Theory.RegisterReadout
