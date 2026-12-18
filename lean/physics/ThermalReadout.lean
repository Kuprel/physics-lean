import math.ThermalReadout
import physics.OperationalEntropy

/-! # Realizing the Gibbs cutoff sequence on reconstructed systems

This constructs preparations. It makes no assertion of equilibration for
an arbitrary physical process.
-/
namespace Theory.ThermalReadout
open Matrix StateCount Laboratory QuantumTheory ModelOperations StateAutomorphisms
  KadisonWigner Reconstruction Thermal Filter

variable {F : ℕ → System} {G H : Type*} [Group G] [Group H] (E : Experiments F G H)
local notation "O" => observed E.m.D

/-- All energy tables at the same size share a single basis detector. -/
theorem finite {N : ℕ} (hn : 1 ≤ N) :
    ∃ f : Fin N → Module.Dual ℝ (F N).Space, (∀ j, f j ∈ (O N).effects) ∧
      (∀ x ∈ (O N).states, ∑ j, f j x = 1) ∧
      ∀ (energy : Fin N → ℝ) (k T : ℝ), ∃ a ∈ (O N).states, ∀ j, f j a = gibbs energy k T j :=
  tables (OperationalEntropy.chart_ok E hn) hn

/-- Fixed tests give the probabilities, the Bose mean and the entropy
with the exact truncation errors for all three. -/
theorem occupation :
    ∃ f : ∀ n, Fin (n+1) → Module.Dual ℝ (F (n+1)).Space,
      (∀ n j, f n j ∈ (O (n+1)).effects) ∧
      (∀ n, ∀ x ∈ (O (n+1)).states, ∑ j, f n j x = 1) ∧
      ∀ (ε k T : ℝ), 0 < ε → 0 < k → 0 < T → ∃ a : ∀ n, (F (n+1)).Space,
        (∀ n, a n ∈ (O (n+1)).states) ∧
        (∀ n j, f n j (a n) = ModeCutoff.levels ε k T n j) ∧
        Statistics (ε/(k*T)) (fun n j => f n j (a n)) :=
  realize O (fun n => OperationalEntropy.coordinates E (Nat.succ_pos n))

end Theory.ThermalReadout
