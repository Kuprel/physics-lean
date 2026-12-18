import CheckRates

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

theorem measured_slope (D : WilsonData B C) :
    LogSlope (fun N => (C.denominator N).val) C.beta (2 * wilsonOneLoop B) := by
  intro ε h
  simpa only [WilsonFamily.mesh,inv_inv] using D.running ε h

/-- Run the history estimate at its top level, with the same coupling
as in the measured Wilson family. -/
theorem history_slope (lattice : YM.Family g.core) (h : lattice.Makes) :
    LogSlope (fun N => (lattice.S.denominator N).val) lattice.beta g.core.slopeConstant := by
  apply slope_of_affine lattice.S.den_strict lattice.path.levels.clock.bar
  intro ε d
  filter_upwards [h.wilson.running ε d] with N q
  intro m
  have z := q N m le_rfl
  simp only [YM.RG.Calendar.hatBeta,YM.Schedule.scale,YM.Schedule.a,inv_inv] at z
  exact z

theorem admissible_slope {D : WilsonData B C} (u : AdmissibleLattice D) :
    LogSlope (fun N => (C.denominator N).val) C.beta g.core.slopeConstant := by
  obtain ⟨lattice,h,v,_⟩ := u
  subst C
  exact history_slope lattice v

/-- A check of the normalization in the two interfaces, using
only the uniqueness of a limit at fixed period. -/
theorem same_slope {D : WilsonData B C} (u : AdmissibleLattice D) :
    2 * wilsonOneLoop B = g.core.slopeConstant := by
  have t (b : ℝ) (a : LogSlope (fun N => (C.denominator N).val) C.beta b) :
      Tendsto (fun N => C.beta N 0 / Real.log (C.denominator N).val) atTop (𝓝 b) := by
    apply Metric.tendsto_nhds.mpr
    intro ε h
    filter_upwards [a ε h] with n p
    rw [Real.dist_eq]
    exact p 0
  exact tendsto_nhds_unique (t _ (measured_slope D)) (t _ (admissible_slope u))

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

#print axioms WilsonPublicCheck.Reflected.measured_slope
#print axioms WilsonPublicCheck.Reflected.history_slope
#print axioms WilsonPublicCheck.Reflected.same_slope
#print axioms WilsonPublicCheck.Reflected.exponential_cube_floor
#print axioms WilsonPublicCheck.Reflected.matched_cube_floor
