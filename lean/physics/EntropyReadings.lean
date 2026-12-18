import math.EntropyReadings
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open Set Filter Topology MeasureTheory Real ExperimentalConditions Shannon

open EntropyReadings

theorem ExperimentalConditions.Response.gaps {s : ℝ → ℝ} {x k : ℝ} (test : Response s x k) :
    ∃ b : ℝ → ℝ, Tendsto b (𝓝[>] 0) (𝓝 k) ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), SealedReadings.productionTest (h*b h - (s (x+h) - s x)) := by
  obtain ⟨b,lim,probes⟩ := test
  exact ⟨b,lim,probes.mono fun _ h => (gap_iff _).mpr h⟩

namespace EntropyReadings
variable {s e : ℝ → ℝ} {θ G ℏ L : ℝ}

theorem entropy_flux_bounds (lab : EntropyExperiment s e θ G ℏ L) :
    Differentiable ℝ s ∧ s 0 ≤ -θ / (4 * (G * ℏ)) ∧
    ∀ x ∈ Ioo 0 L, deriv s x ≤ 2 * π / ℏ * e x := by
  obtain ⟨n,u,g,b,reg,read⟩ := lab.channels
  have h := smooth ((profile_iff_scores s).mpr ⟨n,u,g,b,reg,read⟩)
  refine ⟨h,bound_of_gap ((gap_iff _).mpr lab.cut),fun x hx => ?_⟩
  obtain ⟨w,lim,probes⟩ := (lab.thin x hx).gaps
  exact rate_of_gaps (h x).hasDerivAt lim probes

open EinsteinSheet MetricLightSheets RayTransport Rays Curvature

def arcTest (a : Arc) (m : Matter) (G ℏ L : ℝ) : Prop :=
  EntropyExperiment m.flux (fun x => Horizon.quad (m.stress x) (a.v x)) 0 G ℏ L

theorem stationary {a : Arc} {m : Matter} (field : source a m G L)
    (lab : arcTest a m G ℏ L) : StationaryFlux a m.withRate G ℏ L := by
  obtain ⟨cont,cut,h⟩ := entropy_flux_bounds lab
  exact stationary_flux field cont (by simpa using cut) h

theorem integrated {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (a : X → Arc) (m : X → Matter) (hg : 0 < G) (hh : 0 < ℏ)
    (field : ∀ᵐ y ∂μ, source (a y) (m y) G (a y).solution.stop)
    (lab : ∀ᵐ y ∂μ, arcTest (a y) (m y) G ℏ (a y).solution.stop)
    (hs : Integrable (fun y => ((a y).solution.beam (m y)).entropy (a y).solution.stop) μ)
    (ha : Integrable (fun y => (a y).solution.area (a y).solution.stop) μ) :
    (∫ y, ((a y).solution.beam (m y)).entropy (a y).solution.stop ∂μ) ≤
      (μ.real univ - ∫ y, (a y).solution.area (a y).solution.stop ∂μ) / (4 * (G * ℏ)) :=
  integrated_from_generators μ a (fun y => (m y).withRate) hg hh
    ((field.and lab).mono fun _ h => stationary h.1 h.2) hs ha

open LightSheets Raychaudhuri Horizon Holography

def beamTest (B : Beam) (G ℏ L : ℝ) : Prop :=
  EntropyExperiment B.s B.energy (expansion B.J B.V 0) G ℏ L

theorem conditions {B : Beam} (geom : OpticsTest B G L)
    (lab : beamTest B G ℏ L) : B.withRate.Conditions G ℏ L := by
  obtain ⟨cont,cut,h⟩ := entropy_flux_bounds lab
  exact optical_conditions geom cont cut h

open Spacelike

theorem projection {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (D : Sweep μ) {C : Cones X} {r : X → Set ℝ} (hp : C.Covers D.L r)
    (hr : Integrable (fun y => (D.j y).onSlice (r y)) μ) (hn : D.NoLeakage)
    (hG : 0 < G) (hh : 0 < ℏ)
    (geom : ∀ᵐ y ∂μ, OpticsTest (D.B y) G (D.L y))
    (lab : ∀ᵐ y ∂μ, beamTest (D.B y) G ℏ (D.L y))
    (hf : Integrable (fun y => (D.B y).area (D.L y)) μ) :
    D.regionEntropy r ≤ (D.boundaryArea - D.finalArea) / (4 * (G * ℏ)) :=
  D.withRates.projection hp hr hn hG hh ((geom.and lab).mono fun _ h => conditions h.1 h.2) hf
end EntropyReadings
end
end Theory
