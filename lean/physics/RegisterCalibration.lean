import math.RegisterCalibration
import physics.OperationalRegisters
import physics.WeightedReachability

open Theory.OperationalProperties

namespace Theory.RegisterCalibration
noncomputable section
open scoped ComplexOrder
open Set StateCount ManyTables ManyBitPauli StateAutomorphisms ModelOperations
  Axioms QuantumTheory PairFromModel PairWigner

variable {F : ℕ → StateCount.System} (T : Tables F) (b : Sites F)
  {n : ℕ}

local notation "E" => StateCount.System.Space (F (size n))
local notation "M" => Register (n+1)

variable (O : Operations (F (size n)).Space)

theorem readout (C : E →ₗ[ℝ] M) (record : Axioms.A3 O C)
    (h : Products T b (n := n) fun x => C x = matrix T b n x) :
    Axioms.A3 O (matrix T b n) := by
  rw [← matrix_ext T b h]
  exact record

/-- Assemble the register interface from the same product calibration
at each size. Mixing tests is an extra circuit rule, separate from A1
which concerns preparations. -/
theorem devices (family : Family F) (D : Changes) (J : Chart)
    (w : ∀ n, Apart.Weight (F (size n)))
    (C : ∀ n, (F (size n)).Space →ₗ[ℝ] Register (n+1))
    (hs : ∀ n, 1 ≤ n → (family (size n)).states = Apart.base (w n))
    (hw : ∀ n, 1 ≤ n → Products T b (n := n) fun x =>
      (w n).total x = (matrix T b n x).trace.re)
    (agree : ∀ n, 1 ≤ n → Products T b (n := n) fun x => C n x = matrix T b n x)
    (mix : ∀ n, 1 ≤ n → measurement_mixtures (family (size n)))
    (a2 : ∀ n, 1 ≤ n → A2 (family (size n)))
    (a3 : ∀ n, 1 ≤ n → A3 (family (size n)) (C n))
    (idleRule : AppendIdle T family) (pairAccess : IdlePlacement.PairAccess T family b D J) :
    OperationalRegisters.Devices T b D J family where
  states n hn := preparations_eq T b _ (w n) (hs n hn) (hw n hn)
  read n hn := readout T b _ (C n) (a3 n hn) (agree n hn)
  circuits n hn := ⟨mix n hn,a2 n hn⟩
  pair := pairAccess
  idle := idleRule
end
end Theory.RegisterCalibration
