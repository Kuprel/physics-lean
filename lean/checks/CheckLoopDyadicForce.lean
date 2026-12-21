import checks.CheckLoopThermal
import math.LoopDyadicEnergy

/-!
# Force from a countable table of Wilson rectangles

Bound a single log ratio along powers of two at each positive
rational radius. The finite energy and its quantitative brackets
follow. Its slope at an integer, if it exists, is the static force.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open LoopBounds LoopBounds.Dyadic UnsolvedTargets UnsolvedTargets.Infrared
variable {G : WilsonPublicCheck.Volume.Group} (M : WilsonPublicCheck.Volume.Run G)
  (i : Axis) {c : ℕ → ℕ → Counter}

def staticEnergy (c : ℕ → ℕ → Counter) := Dyadic.energy (volumeValue (table M i) c)

theorem energy_bracket (s : i < timeAxis) (r : RationalLimits (table M i) c)
    (d : Test (volumeValue (table M i) c)) (x : ℚ) (p : 0 < (x:ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      let a := rate (volumeValue (table M i) c x) n;
      -a-C/2^n ≤ staticEnergy M i c x ∧ staticEnergy M i c x ≤ -a := by
  obtain ⟨C,z,k⟩ := bounded_of_eventually (d x p)
  refine ⟨C,z,?_⟩
  intro n
  have e := k.bracket z (((layout M i s).convexity r).time _ p) n
  dsimp only [staticEnergy,Dyadic.energy]
  unfold Dyadic.time at e
  constructor <;> linarith

theorem static_of_dyadic (s : i < timeAxis) (r : RationalLimits (table M i) c)
    (d : Test (volumeValue (table M i) c)) {R : ℕ} {f : ℝ} (p : 0 < R)
    (t : HasDerivAt (staticEnergy M i c) f R) :
    (table M i).staticForce R f := by
  have a := (layout M i s).convexity r
  exact static_of_energy M i s r (d.potential a) p t (d.defects a R p)

theorem force_of_dyadic (s : i < timeAxis) (r : RationalLimits (table M i) c)
    (d : Test (volumeValue (table M i) c)) {F : ℕ → ℝ} (t : Tangents (staticEnergy M i c) F)
    {σ b : ℝ} (h : 0 < σ)
    (e : ForceTauberian.expansion (fun R => staticEnergy M i c R) σ b (Real.pi/12)) :
    confiningStringForce (fun m : WilsonPublicCheck.Volume.Run G => table m i) := by
  have a := (layout M i s).convexity r
  exact force_of_energy M i s r (d.potential a) t (d.defects a) h e

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.staticEnergy
#print axioms WilsonPublicCheck.Creutz.energy_bracket
#print axioms WilsonPublicCheck.Creutz.static_of_dyadic
#print axioms WilsonPublicCheck.Creutz.force_of_dyadic
