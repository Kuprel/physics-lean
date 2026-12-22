import math.EventFiniteNoise
import physics.EventThreeReceivers

/-!
# The three-station forecast with independent logarithmic errors

Use all twelve raw readings only through the stated intervals.
The user of the implication must establish the log error budget
and the input tests. No distribution of errors is assumed.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Example
noncomputable section
open Real Set Orbital Optics

open Errors

theorem uncertain {G : Exterior} {U : Factor G} {A B C : Flash G}
    {a b c : Mark} {e : ℝ} (h : report one U A a e) (k : report two U B b e)
    (n : report three U C c e) (x : Errors.encloses one a.1 a.2 e)
    (y : Errors.encloses two b.1 b.2 e) (z : Errors.encloses three c.1 c.2 e) :
    A.x < B.x ∧ B.x < C.x ∧ B.o ∈ Ioo (19.45:ℝ) 20.58 ∧
    G.F B.x/G.A G.p ∈ Ioo (157.7:ℝ) 162.5 ∧
    AngularRange (U.receives B.x B.orbit.rider) 34.1 36.5 :=
  prediction (recovers h x) (recovers k y) (recovers n z)

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Example
