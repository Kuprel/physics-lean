import math.ChartDevices
import physics.MatrixBasis
import physics.Reconstruction
import physics.DeviceExample
import math.MatrixObservations

namespace Theory.ChartDevices
open QuantumSystems QuantumCone QuantumOperations BitCoords PairTables QuantumReadings
open Matrix QuantumPairExample QubitFromModel ThreeDimensions TwoBits MatrixBasis
open ManyTables PairWigner PairGates PairFromModel
open scoped TensorProduct ComplexOrder
noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "C" => blochChart
local notation "L" => quantumTables 2 2
local notation "S" => Metric.closedBall (0 : E) 1
local notation "Axes" => E ≃ᵃ[ℝ] (Coord 2 → ℝ)
local notation "ix" => (finProdFinEquiv (m := 2) (n := 2))

variable {K : Axes}

local notation "H" => Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ

theorem wiring (hk : Coordinates model K) :
    OperationalRegisters.Wiring model family K := by
  intro J ho hj
  rw [states hk] at hj
  rw [orientation ho hj,changes hk]
  change OperationalRegisters.Devices model.tables (SiteAxes.sites (F := quantumSystem)
    C model.inside K standard) pairChanges standard family
  rw [sites]
  obtain ⟨_,hb⟩ := calibration hk
  exact MatrixBasis.devices hb
end
end Theory.ChartDevices
