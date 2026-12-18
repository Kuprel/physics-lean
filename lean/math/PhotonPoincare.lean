import math.PhotonContinuity
import math.PhotonMasses

/-!
# Frame changes of the photon spectral measures

The implementation acts on the completed field space. It transports
every joint momentum probability and every spectral projection,
including for vectors outside the polynomial domain. Its action on
invariant mass is trivial.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open SpinFrame SpinPoincare MeasureTheory TranslationAlgebra JointMomentum WightmanDomain

def lift := spacetime.U.comp projection

theorem translation_covariance (g : Lifted) (L : Parameter) (x : space.F) :
    evolution.U L (lift g x) = lift g (evolution.U (L.comp (SharpMass.move g.linear)) x) := by
  have e := congrArg (fun k => lift k x) (SharpMass.commute g L).symm
  simp only [map_mul] at e
  exact e

theorem momentum_covariance (g : Lifted) (x : space.F) :
    law evolution (lift g x) = (law evolution x).map (SharpMass.move g.linear) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map,characteristic,translation_covariance,
    (lift g).inner_map_map,characteristic]

theorem projection_covariance (g : Lifted) {S : Set Four} (hS : MeasurableSet S)
    (x : space.F) :
    P evolution hS (lift g x) =
      lift g (P evolution ((SharpMass.move g.linear).measurable hS) x) :=
  MomentumProjection.transport (data evolution) (lift g)
    (SharpMass.move g.linear).measurable (momentum_covariance g) hS x

theorem invariant_mass (a : Ordinary) (x : space.F) :
    massLaw (spacetime.U a x) = massLaw x := by
  obtain ⟨g,rfl⟩ := SpinPoincare.onto a
  change IsolatedMass.masses (law evolution (lift g x)) = _
  rw [momentum_covariance]
  exact IsolatedMass.invariant _ (matrix g.linear) (SpinFrame.frame g.linear)

theorem field_covariance (g : Lifted) (f : realTests) (w : Words realTests) :
    lift g (WightmanDomain.field space f (vector space w)).val =
      (WightmanDomain.field space (frameTest covariant g f)
        (vector space (WightmanDomain.transform (projection g) w))).val :=
  (spacetime.covariance (projection g) f w).trans
    (congrArg (fun t : realTests => (WightmanDomain.field space t
      (vector space (WightmanDomain.transform (projection g) w))).val) (lift_test g f))

end
end Theory.MaxwellReadings.Radiation
