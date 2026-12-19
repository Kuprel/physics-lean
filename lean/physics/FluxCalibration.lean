import math.FluxCalibration
import physics.PhysicalConsequences
import math.GasLightSheet

namespace Theory.FluxCalibration
noncomputable section
open Set Filter Topology Axioms LightSheets

section Gas
open MeasureTheory GasLightSheet GasFlux
variable {P ι : Type*} [MeasurableSpace P] {μ : Measure P}
  {p : P → BoltzmannCollision.Four} {F : ℝ → P → ℝ}
  {J V : ℝ → LightSheets.Screen} {R : ℝ → LightSheets.Tensor}
  {G ℏ c m : ℝ}

theorem gas_conditions (s : ι → Set ℝ) (spectrumBound : A24 s) (i : ι) (included : levels p ⊆ s i)
    (shell : GasFlux.shell p m) (geom : Geometry (beam μ p F J V R) G c)
    (controls : Controls μ p F J V G ℏ c) :
    (beam μ p F J V R).Conditions G ℏ c := by
  obtain ⟨L,floor⟩ := spectrumBound i
  exact GasLightSheet.conditions (L := L) (fun _ hx => floor (included hx)) shell geom controls
end Gas
end
end Theory.FluxCalibration
