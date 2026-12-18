import math.HeavySector
import physics.ActionScale

namespace Theory.HeavySector
open MassiveResponse ActionScale PlanckResponse Scales FirstOrderAction
open PalatiniVariation Curvature Matrix
noncomputable section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (B : W →ₗ[ℝ] W) {E : ℝ}

variable (k : Vec) (H : Tensor) (s : FirstOrder) (κ : ℝ) (F T : Mat 4 FirstOrder)
    (G : W →L[ℝ] Tensor) (J : Tensor →L[ℝ] W)

theorem collider (hH : ∀ i j, H i j = H j i) (hs : IsUnit s)
    (hv : Volume (waveD (E • k)) (waveConnection (E • k) H) s) (hT : Tᵀ = T)
    (stat : coupled (E • k) H s κ F T)
    (mass : ∀ z, planckSq * ‖z‖ ≤ ‖B z‖) (mixing : ‖G‖ * ‖J‖ ≤ 1)
    (he : E^2 ≤ (colliderGeV * GeV)^2) :
    (∃! w, system B G J E (drive H κ F T) w) ∧
    ∀ w, system B G J E (drive H κ F T) w →
      ‖w.1 - E^2 • gravity k H‖ ≤ 1.31e-30 * ‖E^2 • gravity k H‖ :=
  correction B k H s κ F T G J hH hs hv hT stat scale_positive mass mixing
    (collider_error he).1 (collider_error he).2

end
end Theory.HeavySector
