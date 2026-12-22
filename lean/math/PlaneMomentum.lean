import math.AxisSpectrum
import math.PlaneMass
import math.TimeCovariance
import math.TimeLocality
import math.OperatorDynamics
import math.OperatorResolvent

/-!
# Joint energy and momentum of the local field

Restrict the joint measure construction to the plane by letting the
two unused translation directions act trivially. The resulting finite
positive measures give all translation matrix elements by polarization.
Their supports lie above the same mass threshold, apart from the origin.
-/
namespace Theory.PlaneMomentum
open MeasureTheory Filter
open BulkDistribution (Plane)
open TranslationAlgebra (Parameter Action axis)
open SpinFrame (Four)
open WightmanDomain (Motion)

open scoped InnerProductSpace
noncomputable section

def project (p : Four) : Plane := (p 0,p 1)
def displacement (L : Parameter) : Plane := (-L (Pi.single 0 1),L (Pi.single 1 1))
def dual (u : Plane) : Parameter := u.1 • JointMomentum.coord 0 - u.2 • JointMomentum.coord 1
def pair (u p : Plane) := u.1*p.1-u.2*p.2

theorem eval (u : Plane) (p : Four) : dual u p = pair u (project p) := rfl

theorem line (s : ℝ) (u : Plane) : displacement ((-s) • dual u) = s • u := by
  ext <;> simp [displacement,eval,pair,project]

theorem translate_add (u v : Plane) :
    PlanePoincare.translate (u+v) = PlanePoincare.translate u * PlanePoincare.translate v := by
  apply PlanePoincare.ext
  · change u+v = u+PlaneAction.boost.L 0 v
    rw [PlaneAction.Flow.zero]
  exact (zero_add _).symm

theorem translate_cont : Continuous PlanePoincare.translate :=
  continuous_induced_rng.mpr (continuous_id.prodMk continuous_const)

theorem disp_cont : Continuous displacement :=
  ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1 : Four)).continuous.neg).prodMk
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1 : Four)).continuous

def observer (a : ℝ) : Plane := (Real.cosh a,Real.sinh a)

theorem flow_ext {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (F G : Stone.Flow X) (e : ∀ s, F.U s = G.U s) : F = G := by
  have h : F.U = G.U := funext e
  cases F
  cases G
  cases h
  rfl

theorem project_cont : Continuous project := (continuous_apply 0).prodMk (continuous_apply 1)

end
end Theory.PlaneMomentum
