import CheckRates
import physics.WilsonRates
import CheckMatchedValues

/-!
# Quantitative gap estimates and a constraint from nontriviality

The continuum spacing of a test grid can be arbitrarily small even
though every displacement used on the lattice is an integer multiple
of the inverse mesh. A positive continuum energy bounds the possible
exponential rates along that same refinement.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open PerturbativeMatching
namespace Reflected
open Wilson Wilson.ObservablePhases Mirror WilsonHankel WilsonDyadic
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

variable {g : GaugeGroup} {C : WilsonFamily g}
  {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C}

variable {G : {g : GaugeGroup // g.IsSimple}}

section
open WilsonBootstrap Rectangle

/-- In a realizing construction every successful two-cube test has
a positive lower bound on its physical side. This conclusion does not
assume that a test succeeds, that a mass gap exists or that bare
couplings on different volumes are equal. -/
theorem cube_floor {B : Maxwell.Reference G.val} {run : Construction G.val}
    (r : run.Realizes B) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ m in atTop, ∀ᶠ N in atTop, ∀ n : ℕ+,
      CubeTest run.family.haar (run.family.beta N m) n →
        a * (run.family.denominator N).val < (n.val:ℝ) := by
  let C := run.family
  obtain ⟨R,rp,y⟩ := cost_floor (G := G) r
  refine ⟨min 1 (exponent/(8*R)),lt_min zero_lt_one (div_pos exponent_pos (by positivity)),?_⟩
  filter_upwards [y,C.periodStrict.tendsto_atTop.eventually (eventually_ge_atTop 2)] with m h p
  filter_upwards [h] with N d n t
  have := C.probability
  have := C.invariantHaar
  let q := halfSide (extent_eq r.1 N m)
  have a : 2*q.val = (C.period m).val * (C.denominator N).val := by
    rw [← PNat.mul_coe]
    exact congrArg PNat.val (halfSide_eq (extent_eq r.1 N m))
  apply lower_size rp p a
  intro j
  have v := d.trans_le (min_le_left _ _)
  rw [vacuumError,shortfall_axial (extent_eq r.1 N m)] at v
  exact v.trans_le ((transfer C.haar (C.beta N m)).exponential
    ((cubeTest_iff _ _ _).mp t) j timeAxis)

end

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.cube_floor
