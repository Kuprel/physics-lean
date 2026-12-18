import math.VacuumSource

/-!
# Finite counterterm sums and equality of the full solution sets
-/
namespace Theory.VacuumShifts
noncomputable section
open Matrix Curvature VacuumSource Filter Set
open scoped Topology

/-- A spacetime-constant offset. The summation includes both endpoints. -/
def offset (b : ℕ → ℝ → ℝ) (K : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), b j K

theorem offset_zero (b) (K) : offset b K 0 = b 0 K := by simp [offset]

theorem offset_succ (b) (K) (n) :
    offset b K (n+1) = offset b K n + b (n+1) K := Finset.sum_range_succ _ _

/-- Keep the geometry and both matter fields as unknowns. -/
structure Fields (A : Type*) where
  g : Tensor A
  h : Tensor A
  φ : A
  ρ : A

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  (δ : Fin 4 → Derivation ℝ A A) (Λ κ a : ℝ)

def solutions (b : ℝ) : Set (Fields A) :=
  {u | Equations δ u.g u.h u.φ u.ρ Λ κ b}

theorem constant_offset (b : ℕ → ℝ → ℝ) (K n i) :
    δ i (algebraMap ℝ A (offset b K n)) = 0 :=
  Derivation.map_algebraMap _ _

/-- Cancellation already holds off shell for every inverse metric pair. -/
theorem finite_shift (u : Fields A) (hu : u.g*u.h = 1)
    (b : ℕ → ℝ → ℝ) (K n) :
    let c := offset b K n
    lagrangian δ u.h u.φ u.ρ (a+c) =
      lagrangian δ u.h u.φ u.ρ a + ∑ j ∈ Finset.range (n+1), algebraMap ℝ A (b j K) ∧
    stress δ u.g u.h u.φ u.ρ (a+c) = stress δ u.g u.h u.φ u.ρ a + c • u.g ∧
    project u.g u.h (stress δ u.g u.h u.φ u.ρ (a+c)) =
      project u.g u.h (stress δ u.g u.h u.φ u.ρ a) := by
  intro c
  obtain ⟨l,s⟩ := shift δ u.g u.h u.φ u.ρ a c
  refine ⟨?_,s,?_⟩
  · simpa only [c,offset,map_sum] using l
  rw [s,← algebraMap_smul (R:=ℝ) (A:=A),project_add _ _ hu]

/-- No restriction on the signs, growth or regularity of any bⱼ.
Both directions of the equality hold for every choice of fields. -/
theorem solution_sets (b : ℕ → ℝ → ℝ) (K n) :
    solutions δ Λ κ (a + offset b K n) = solutions δ Λ κ a :=
  Set.ext fun u => shift_iff δ u.g u.h u.φ u.ρ Λ κ a _

theorem arbitrary_levels (b b' : ℝ) : solutions δ Λ κ b = solutions δ Λ κ b' := by
  have e := solution_sets δ Λ κ b' (fun _ _ => b-b') 0 0
  rwa [offset_zero,add_sub_cancel] at e

/-- The set of attainable values of every field observable is unchanged
even if the two regulators have unrelated bare levels. -/
theorem observable_range {Y : Type*} (readout : Fields A → Y)
    (b b' : ℕ → ℝ → ℝ) (K K' n n') :
    readout '' solutions δ Λ κ (a + offset b K n) =
    readout '' solutions δ Λ κ (a + offset b' K' n') := by
  rw [solution_sets,solution_sets]


end
end Theory.VacuumShifts
