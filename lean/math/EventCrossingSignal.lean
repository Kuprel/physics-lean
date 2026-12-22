import math.EventCrossingDensity
import math.EventCircularBlind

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

abbrev Pass (q : Batch) (U : Base) (h : U.small Halo.pulse) :=
  Shows q ((U.frame Halo.pulse h).tide Tilt.n passing)

theorem signal {q : Batch} {U : Base} {h : U.small Halo.pulse} (v : Pass q U h)
    (k : radial U = 401/640) :
    800*tide q - 81/320 = U.density 20 := by
  have e := congrArg Prod.fst halo_answer
  have z : conclusion U Halo.pulse = target := Prod.ext e k
  have s := one v
  rw [z,target,densityOf,pressure_halo] at s
  change 2*(20:ℝ)^2*tide q+401/640-1-2*(-77/1280) = U.density 20 at s
  linarith only [s]

theorem reference {p q : Batch} {h : Halo.factor.small Halo.pulse}
    (b : Shows p ((Halo.factor.frame Halo.pulse h).tide Tilt.n still))
    (v : Pass q Halo.factor h) :
    tide p = 401/1024000 ∧ tide q = 81/204800 ∧ tide q - tide p = 1/256000 := by
  have a := signal v original.1
  rw [original.2] at a
  have c := null b v
  rw [← pressure,halo_answer,pressure_halo] at c
  change 2*(tide q-tide p) = (Halo.factor.density 20 + -77/1280)/20^2 at c
  rw [original.2] at c
  exact ⟨by linarith,by linarith,by linarith⟩

end
end Theory.EventGeometry.Crossing
