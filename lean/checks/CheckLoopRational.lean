import checks.CheckLoopStatic
import math.LoopPhysical

/-!
# A countable Wilson data condition for both inner limits

The raw table is the mean normalized real trace. The only additional
assumption concerns values of the renormalized log at positive
rational lengths, with lengths rounded down to a lattice site.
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

def lastLength (v n : ℕ) :=
  (M.1.family.period v * M.1.family.denominator n).val - 1

theorem layout (s : i < timeAxis) : Layout (table M i) (lastLength M) := by
  refine ⟨fine_mesh M i,?_,?_⟩
  · intro K
    filter_upwards [M.1.family.periodStrict.tendsto_atTop.eventually (eventually_gt_atTop K)]
      with v a
    filter_upwards with n
    have k := Nat.mul_lt_mul_of_pos_right a (M.1.family.denominator n).pos
    change K*(M.1.family.denominator n).val ≤
      (M.1.family.period v).val * (M.1.family.denominator n).val - 1
    omega
  filter_upwards with v
  filter_upwards [validity M i s] with n a
  exact a v 0 0

variable {c : ℕ → ℕ → Counter}

theorem rectangle_limits (s : i < timeAxis) (r : RationalLimits (table M i) c)
    {x y : ℝ} (h : 0 < x) (p : 0 < y) :
    infiniteBox (rounded (table M i) c x y) (volumeValue (table M i) c x y) :=
  ⟨_,(layout M i s).values r h p⟩

theorem inner_limits (s : i < timeAxis) (r : RationalLimits (table M i) c)
    {R : ℕ} (p : 0 < R) :
    ∀ᶠ T in atTop, ∃ z, infiniteBox ((table M i).force R T) z :=
  (layout M i s).inner r p (representation M i s R)

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.lastLength
#print axioms WilsonPublicCheck.Creutz.layout
#print axioms WilsonPublicCheck.Creutz.rectangle_limits
#print axioms WilsonPublicCheck.Creutz.inner_limits
