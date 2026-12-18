import math.BTZReadings
import physics.ExperimentalConditions
import physics.BoundaryReadings

namespace Theory.BTZReadings
noncomputable section
open Real BTZ Filter Topology Holography BoundaryReadings BTZCount ExperimentalConditions
variable {L G p q T : ℝ}

variable {ι : Type*} {D : Data ι}
variable (lab : CylinderExperiment (brownHenneaux L G) D)

theorem thermal_from_boundary (hL : 0 < L) (hG : 0 < G) (hq : |q| < p) :
    (∃! T, regular L G p q T) ∧
    (∀ T, regular L G p q T → surfaceGravity L p q = 2 * π * T) ∧
    counted (gravitationalSpectrum lab hL hG) p q 0 = 0 ∧ ContinuousOn (counted (gravitationalSpectrum lab hL hG) p q) (Set.Ici 0) ∧
    (∀ t : ℝ, 0 < t → DifferentiableAt ℝ (counted (gravitationalSpectrum lab hL hG) p q) t ∧
      deriv (fun x => mass L G (x*p) (x*q)) t =
        temperature L (t*p) (t*q) * deriv (counted (gravitationalSpectrum lab hL hG) p q) t +
        angularVelocity L (t*p) (t*q) * deriv (fun x => spin L G (x*p) (x*q)) t) :=
  btz_thermal_reference (gravitationalSpectrum lab hL hG) hL hG hq

theorem page_from_boundary (hL : 0 < L) (hG : 0 < G) (hT : 0 < T) :
    regular L G (equilibrium L T) 0 T ∧
    let F := mass L G (equilibrium L T) 0 - T * counted (gravitationalSpectrum lab hL hG) (equilibrium L T) 0 1
    (thermalAdS G < F ↔ T < critical L) ∧
    (F = thermalAdS G ↔ T = critical L) ∧
    (F < thermalAdS G ↔ critical L < T) :=
  page (gravitationalSpectrum lab hL hG) hL hG hT

end
end Theory.BTZReadings
