import math.EventMeasuredShell
import physics.EventFiniteHalo
import physics.EventFiniteNoise

/-!
# A shell crossing the ambiguous location in the example

The two endpoint radii are 16 and 24. A common flash at 6
makes the long runs eligible everywhere from 16 outward.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
noncomputable section
open Real Set Orbital Optics AxisSurvey.Span

open Filter Topology

def shell : ℝ × ℝ := (3497/6720,3497/53760)

theorem shell_value :
    (total Halo.factor inner outer,average Halo.factor inner outer) = shell := by
  rw [← answer Halo.dominant]
  norm_num [shell,pair,mean,change,mass,radius,conclusion,Sparse.result,
    Flash.x,inner,outer,station,Halo.factor,Halo.d,Halo.e,Halo.model,Halo.f]

theorem observe {W : Set (ℝ × ℝ)} (h : W ∈ 𝓝 shell) :
    ∀ᶠ j in atTop, ∃ (z : Reports) (ε : ℝ), Ends Halo.factor inner outer j z ∧ 0 < ε ∧
      ∀ y : Reports, max (dist y.1 z.1) (dist y.2 z.2) < ε → Forces W j y := by
  rw [← shell_value] at h
  exact ninety_six Halo.dominant
    (available Halo.dominant (share_ok (F:=inner) le_rfl le_rfl))
    (available Halo.dominant (share_ok (F:=outer) le_rfl (by norm_num [outer,station])))
    (by norm_num [inner,outer,station]) h

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
