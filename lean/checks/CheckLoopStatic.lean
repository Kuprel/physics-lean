import checks.CheckLoopScaleWilson
import math.LoopOrdered

/-!
# Sufficient measurements for the Wilson force

A test on coarse values proves existence of the nested microscopic
limits. If a supporting potential has the string expansion, those
measurements imply the force predicate of U27. The group and run
are parameters throughout.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open LoopBounds UnsolvedTargets UnsolvedTargets.Infrared
variable {G : WilsonPublicCheck.Volume.Group} (M : WilsonPublicCheck.Volume.Run G) (i : Axis)

def series (R : ℕ) (x : Box) := frame M i R x.1 x.2.1 x.2.2

theorem representation (s : i < timeAxis) (R : ℕ) :
    Represents (table M i) R (series M i R) := by
  apply eventually_curry_iff.mpr
  refine Eventually.of_forall fun T => eventually_curry_iff.mpr ?_
  filter_upwards [four_corners M i s R T] with v a
  filter_upwards [a,validity M i s] with n e k
  exact ⟨k v R T,e,fine_eq M i e⟩

theorem static_of_probes (s : i < timeAxis) {R : ℕ} {z : ℝ}
    (c : Tested (series M i R) z) : (table M i).staticForce R z :=
  c.static (representation M i s R)

theorem force_of_probes (s : i < timeAxis) {F V : ℕ → ℝ} {σ b : ℝ}
    (c : ∀ R, 0 < R → Tested (series M i R) (F R))
    (v : ForceTauberian.supports V F) (k : 0 < σ)
    (e : ForceTauberian.expansion V σ b (Real.pi/12)) :
    confiningStringForce (fun m : WilsonPublicCheck.Volume.Run G => table m i) :=
  LoopBounds.conclude (model := M) (t := fun m => table m i) (fine_mesh M i)
    (fun R p => ⟨series M i R,representation M i s R,c R p⟩) v k e

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.series
#print axioms WilsonPublicCheck.Creutz.representation
#print axioms WilsonPublicCheck.Creutz.static_of_probes
#print axioms WilsonPublicCheck.Creutz.force_of_probes
