import checks.CheckTraceWardState
import checks.CheckTraceParticle
import math.JointShellVisibility

/-!
# Comparison of trace and energy-density spectra in the same selected phase

The full tensor state dominates a fixed scalar contribution. In every
energy window extending above a trace mass, the time-time component
must have weight at that invariant mass.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Stress
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
  {v : M.hierarchy.H.carrier} {m a b : ℝ} {S : Set ℝ}

theorem conservation (P : Phases M.hierarchy)
    (u : Tendsto (energy P).vectors atTop (𝓝 v)) :
    JointShell.Conservation (jointData M.properties.1 (point M)) (jointData M.properties.1 v) := by
  intro l
  obtain ⟨w,q⟩ := conserved_state M P u l
  exact ⟨_,q⟩

theorem scalar_lower (P : Phases M.hierarchy)
    (u : Tendsto (energy P).vectors atTop (𝓝 v)) :
    (JointShell.shells (mass M)).withDensity JointShell.scalarWeight ≤
      (jointData M.properties.1 v).pairs := by
  rw [← mass_energy]
  exact (conservation M P u).lower

theorem domination (P : Phases M.hierarchy)
    (u : Tendsto (energy P).vectors atTop (𝓝 v)) :
    JointShell.shells (mass M) ≪ (jointData M.properties.1 v).pairs :=
  (conservation M P u).domination (mass_law M) (mass_energy M)

theorem visible (P : Phases M.hierarchy)
    (u : Tendsto (energy P).vectors atTop (𝓝 v)) (j : a < b)
    (p : 0 < mass M (S ∩ Iio b)) :
    0 < (jointData M.properties.1 v).pairs (S ×ˢ Ioo a b) :=
  pos_iff_ne_zero.mpr fun e => p.ne' ((conservation M P u).window
    (mass_law M) (mass_energy M) j e)

theorem visible_atom (P : Phases M.hierarchy)
    (u : Tendsto (energy P).vectors atTop (𝓝 v)) (j : a < b) (r : m < b)
    (z : component M {m} ≠ 0) :
    0 < (jointData M.properties.1 v).pairs ({m} ×ˢ Ioo a b) := by
  apply visible M P u j
  rw [inter_eq_left.mpr (show ({m} : Set ℝ) ⊆ Iio b from singleton_subset_iff.mpr r)]
  exact (particle M).mp z

theorem stress_threshold (h : Charge.excludes M.hierarchy m) :
    mass M (Iio m) = 0 := by
  obtain ⟨P⟩ := M.refinement.continuum.vacuumSectors
  obtain ⟨w,u⟩ := (energy P).limit M.properties.1 P
  exact (conservation M P u).threshold (mass_law M) (mass_energy M)
    (energy_point M.properties.1 P h u)

theorem above_energy : mass M (Iio M.energyRate) = 0 :=
  stress_threshold M (Charge.density_exclusion M)

theorem energy_bound (p : component M {m} ≠ 0) : M.energyRate ≤ m := by
  exact le_of_not_gt fun e => ((particle M).mp p).ne' (measure_mono_null
    (singleton_subset_iff.mpr e) (above_energy M))

theorem invisible (p : Motion.threshold M < M.energyRate) :
    component M {Motion.threshold M} = 0 :=
  Classical.byContradiction fun z => p.not_ge (energy_bound M z)

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.conservation
#print axioms WilsonPublicCheck.Trace.scalar_lower
#print axioms WilsonPublicCheck.Trace.domination
#print axioms WilsonPublicCheck.Trace.visible
#print axioms WilsonPublicCheck.Trace.visible_atom
#print axioms WilsonPublicCheck.Trace.stress_threshold
#print axioms WilsonPublicCheck.Trace.above_energy
#print axioms WilsonPublicCheck.Trace.energy_bound
#print axioms WilsonPublicCheck.Trace.invisible
