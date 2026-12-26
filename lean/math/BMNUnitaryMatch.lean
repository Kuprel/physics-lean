import math.BMNUnitaryGenerator
import math.BMNUnitaryRotation

/-!
# A finite-band dictionary for the two interacting Hamiltonians
-/
namespace Theory.PlaneWave.Comparison
noncomputable section
set_option autoImplicit false

open Matrix Filter Topology Modes
variable {M : ℕ} {g : ℝ}

def difference (M : ℕ) (g : ℝ) := free M g - plane M g

/-- Compare in the basis of the planar one-loop modes. Both full compressed
matrices enter here, including their off-diagonal elements. -/
def Aligned (g : ℝ) (X : Operator M) :=
  Tendsto (fun J : ℕ => (J:ℝ) •
    (changed g X (J:ℝ)⁻¹ - particle M J g - difference M g)) atTop (𝓝 0)

theorem comparison_rate (g : ℝ) {X : Operator M} (s : X ∈ skewAdjoint (Operator M)) :
    Tendsto (fun J : ℕ => (J:ℝ) •
      (changed g X (J:ℝ)⁻¹ - particle M J g - difference M g)) atTop
      (𝓝 (scattering M g + (free M g * X - X * free M g) - interaction M g)) := by
  have h := inverse_rate (changed_deriv g s)
  rw [changed_zero] at h
  apply (h.sub (particle_rate M g)).congr'
  refine Eventually.of_forall fun J => ?_
  simp only [difference,← smul_sub]
  congr 1
  abel

theorem aligned_iff (hg : 0 < g) {X : Operator M} (s : X ∈ skewAdjoint (Operator M)) :
    Aligned g X ↔ X = generator M g := by
  constructor
  · intro h
    exact forced_generator hg s (sub_eq_zero.mp (tendsto_nhds_unique (comparison_rate g s) h))
  rintro rfl
  have h := comparison_rate g s
  rw [show scattering M g + (free M g * generator M g - generator M g * free M g) =
    interaction M g from commuting M hg,sub_self] at h
  exact h

theorem diagonal_difference (g : ℝ) (i j : Gap M) :
    difference M g i j = if i = j then bulkShift g i.val - leading g i.val else 0 := by
  simp only [difference,Matrix.sub_apply,free,plane,diagonal_apply]
  split
  · unfold bulkShift
    ring
  · ring

theorem cubic_bound (hg : 0 ≤ g) (i j : Gap M) :
    |difference M g i j| ≤ g^3*i.val^6/8 := by
  rw [diagonal_difference]
  split
  · obtain ⟨a,b⟩ := bulk_bounds hg i.val
    unfold leading
    rwa [abs_of_nonneg a]
  rw [abs_zero]
  positivity

/-- The two limits are taken separately. No claim of uniformity as
the number of modes increases is made here. -/
theorem band_dictionary (M : ℕ) (hg : 0 < g) :
    ∃ U : ℝ → Operator M, U 0 = 1 ∧ (∀ z, U z ∈ unitary (Operator M)) ∧
      Tendsto (fun J : ℕ => (J:ℝ) •
        (star (U (J:ℝ)⁻¹) * hamiltonian M g (J:ℝ)⁻¹ * U (J:ℝ)⁻¹ -
          particle M J g - difference M g)) atTop (𝓝 0) ∧
      (∀ i j : Gap M, i ≠ j → difference M g i j = 0) ∧
      (∀ i j : Gap M, |difference M g i j| ≤ g^3*i.val^6/8) := by
  have s := generator_skew M hg.le
  exact ⟨rotate (generator M g),rotation_zero _,rotation_unitary s,(aligned_iff hg s).mpr rfl,
    fun i j h => by rw [diagonal_difference,ite_eq_right h],cubic_bound hg.le⟩

end
end Theory.PlaneWave.Comparison
