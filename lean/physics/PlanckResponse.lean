import math.PlanckResponse
import physics.Scales

/-! # A numerical specialization of the relative error estimate -/
namespace Theory.PlanckResponse
open Scales MassiveResponse
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (K : V →L[ℝ] V)
    {E : ℝ} {x y : V}

/-- Squared Planck energy in J² from C1, C2 and C4. -/
def planckSq : ℝ := hbar_SI * c_SI ^ 5 / G_SI

theorem planck_normalization : planckSq * G_SI * (2 * Real.pi) =
    QEDCoulomb.planckSI * c_SI ^ 5 := by
  have ne : G_SI ≠ 0 := by norm_num [G_SI]
  rw [planckSq, div_mul_cancel₀ _ ne, mul_right_comm, reduced_planck_normalization]

theorem scale_positive : 0 < planckSq :=
  lt_of_le_of_lt (sq_nonneg _) planck_energy_value.1

theorem collider_error (he : E^2 ≤ (colliderGeV * GeV)^2) :
    E^2 < planckSq ∧ E^2 / planckSq ≤ 1.31e-30 * (1 - E^2 / planckSq) := by
  have hq : E^2 / planckSq < 1.3e-30 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right he scale_positive.le) lhc_suppression_value.2
  exact ⟨(div_lt_one scale_positive).mp (by linarith),by linarith⟩

theorem collider (h : y = x + E^2 • K y) (hk : ‖K‖ ≤ 1 / planckSq)
    (he : E^2 ≤ (colliderGeV * GeV)^2) :
    ‖y - x‖ ≤ 1.31e-30 * ‖x‖ :=
  relative_error K h scale_positive hk (collider_error he).1 (collider_error he).2

theorem gravity_collider (K : Tensor →L[ℝ] Tensor) (k : Vec) (H Y : Tensor)
    (h : Y = gravity (E • k) H + E^2 • K Y) (hk : ‖K‖ ≤ 1 / planckSq)
    (he : E^2 ≤ (colliderGeV * GeV)^2) :
    ‖Y - E^2 • gravity k H‖ ≤ 1.31e-30 * ‖E^2 • gravity k H‖ :=
  gravity_error K k H Y h scale_positive hk (collider_error he).1 (collider_error he).2

end
end Theory.PlanckResponse
