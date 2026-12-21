import checks.CheckLoopRational
import math.LoopLateProbes

/-!
# Force from static energy for the Wilson measure

The three-time defect needs an upper bound at each radius. Time
asymptotics of spatial derivatives and mixed derivatives are
conclusions of the argument.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open LoopBounds UnsolvedTargets UnsolvedTargets.Infrared
variable {G : WilsonPublicCheck.Volume.Group} (M : WilsonPublicCheck.Volume.Run G)
  (i : Axis) {c : ℕ → ℕ → Counter} {V : ℝ → ℝ}

theorem static_of_energy (s : i < timeAxis) (r : RationalLimits (table M i) c)
    (p : Potential (volumeValue (table M i) c) V) {R : ℕ} {f : ℝ} (a : 0 < R)
    (t : HasDerivAt V f R) (d : BoundedTime (volumeValue (table M i) c) R) :
    (table M i).staticForce R f :=
  static_of_probes M i s (((layout M i s).macroscopic r R).tested
    ((layout M i s).convexity r) p a t d)

theorem force_of_energy (s : i < timeAxis) (r : RationalLimits (table M i) c)
    (p : Potential (volumeValue (table M i) c) V) {F : ℕ → ℝ} (t : Tangents V F)
    (d : ∀ R, 0 < R → BoundedTime (volumeValue (table M i) c) R) {σ b : ℝ}
    (h : 0 < σ) (e : ForceTauberian.expansion (fun R => V R) σ b (Real.pi/12)) :
    confiningStringForce (fun m : WilsonPublicCheck.Volume.Run G => table m i) := by
  have l := layout M i s
  have k := l.convexity r
  exact force_of_probes M i s (fun R j => (l.macroscopic r R).tested k p j (t R j) (d R j))
    (p.supports k t) h e

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.static_of_energy
#print axioms WilsonPublicCheck.Creutz.force_of_energy
