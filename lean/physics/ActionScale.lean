import math.ActionScale
import physics.PlanckResponse

namespace Theory.ActionScale
open Matrix Curvature FirstOrderAction PalatiniVariation MassiveResponse
open CoupledAction PlanckResponse Scales
noncomputable section
variable (k : Vec) (H : Tensor) (s : FirstOrder) (κ : ℝ) (F T : Mat 4 FirstOrder)

theorem collider_bound (E : ℝ) (K : Tensor →L[ℝ] Tensor) (Y : Tensor)
    (hH : ∀ i j, H i j = H j i) (hs : IsUnit s)
    (hv : Volume (waveD (E • k)) (waveConnection (E • k) H) s) (hT : Tᵀ = T)
    (stat : coupled (E • k) H s κ F T)
    (response : Y = drive H κ F T + E^2 • K Y)
    (hk : ‖K‖ ≤ 1 / planckSq) (he : E^2 ≤ (colliderGeV * GeV)^2) :
    ‖Y - E^2 • gravity k H‖ ≤ 1.31e-30 * ‖E^2 • gravity k H‖ :=
  correction_bound k H s κ F T E K Y hH hs hv hT stat response scale_positive hk
    (collider_error he).1 (collider_error he).2

end
end Theory.ActionScale
