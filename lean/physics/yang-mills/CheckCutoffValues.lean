import CheckCutoff
import CheckRatesValues

/-!
# A lower exponential scale along the Wilson running coupling

The calibrated slope comes directly from the measured family. On a
matched construction it also follows from the multiscale history.
Every successful pair of cubes must have a side growing at least as
fast as the exponential rates strictly below the reciprocal slope.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Reflected
open Wilson WilsonDyadic PerturbativeMatching

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

variable {G : {g : GaugeGroup // g.IsSimple}}

theorem exponential_cube_floor {B : Maxwell.Reference G.val} {run : Construction G.val}
    (r : run.Realizes B) {a : ℝ} (h : 0 < a) (u : a * (2 * wilsonOneLoop B) < 1) :
    ∀ᶠ m in atTop, ∀ᶠ N in atTop, ∀ n : ℕ+,
      CubeTest run.family.haar (run.family.beta N m) n →
        Real.exp (a * run.family.beta N m) < (n.val:ℝ) := by
  obtain ⟨D,_⟩ := r.2
  obtain ⟨b,d,e⟩ := cube_floor (G := G) r
  filter_upwards [e] with m w
  filter_upwards [w,(measured_slope D).exp_lower run.family.denominatorStrict h u d] with N v z
  exact fun n t => (z m).trans (v n t)

theorem matched_cube_floor {run : Construction G.val} (w : MatchedRun run) {a : ℝ}
    (h : 0 < a) (u : a < 1 / G.val.core.slopeConstant) :
    ∀ᶠ m in atTop, ∀ᶠ N in atTop, ∀ n : ℕ+,
      CubeTest run.family.haar (run.family.beta N m) n →
        Real.exp (a * run.family.beta N m) < (n.val:ℝ) := by
  apply exponential_cube_floor (G := G) w.realizes h
  rw [same_slope w.admissible]
  exact (lt_div_iff₀ (YM.Gauge.slopeConstant_pos (GaugeGroup.coreSimple G.property))).mp u

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.exponential_cube_floor
#print axioms WilsonPublicCheck.Reflected.matched_cube_floor
