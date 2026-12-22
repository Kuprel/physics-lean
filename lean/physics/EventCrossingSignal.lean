import math.EventCrossingSignal
import physics.EventCircularBlind

/-!
# A separating prediction for the finite halo experiment

Every possible density in the sharp interval gives a different
normal tide for a radial flyby. The circular probabilities agree at
all times for all choices of orientation at the sampled orbits.
-/
namespace Theory.EventGeometry.Crossing
noncomputable section
open Real Set Filter Topology

open Orbital Spherical Spherical.Radial Spherical.Optics
open Perturb AxisSurvey.Span

variable {ι : Type*} [Fintype ι] (S : ι → Shot Halo.model)

theorem contrast {δ y : ℝ} (d : 0 < δ) (a : 77/1280 ≤ y) :
    ∃ (U : Base) (h : U.small Halo.pulse), Clocks.Isolated U ∧ Fits S U ∧
      (∀ r, |U.D r - Halo.factor.D r| < δ) ∧
      (∀ i, Indistinguishable U Halo.factor (S i).flash) ∧
      Indistinguishable U Halo.factor Halo.pulse ∧
      radial U = 401/640 ∧ U.density 20 = y ∧
      (∃ q, Pass q U h) ∧ (∀ q, Pass q U h → tide q = (y+81/320)/800) := by
  obtain ⟨U,n,g,b,j,m,r,_,u⟩ := all_times S d a
  let h := U.allows n.energy Halo.pulse
  refine ⟨U,h,n,g,b,j,m,r,u,realizable _,fun q v => ?_⟩
  linarith only [signal v r,u]

end
end Theory.EventGeometry.Crossing
