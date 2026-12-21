import checks.CheckWardExpansion
import math.JointShellInverse

/-!
# No massless trace particle in the selected Wilson vacuum

Control every Borel set of small invariant masses by the time-time
stress state in a fixed energy interval. The estimate is simultaneous
in the set and the mass cutoff, giving an integrable inverse fourth
power even if the positive spectrum has no gap.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Stress
variable {H : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel H)

theorem ward_measure : ∃ v : M.hierarchy.H.carrier, ∀ L : ℝ, ∃ w : M.hierarchy.H.carrier,
    JointShell.WardBalance (jointData M.properties.1 (point M))
      (jointData M.properties.1 v) (jointData M.properties.1 w) L := by
  obtain ⟨P⟩ := M.refinement.continuum.vacuumSectors
  obtain ⟨W⟩ := M.refinement.continuum.ward
  have h := M.properties.1
  have b := M.refinement.continuum.trace
  have a := M.refinement.continuum.fieldSpace
  have d (t : ℝ) (p : 0 < t) (x : Space) :
      traced M.hierarchy t x = WardRadial.read (jointData h (point M)) t x := by
    rw [WardRadial.read_eq,point_reads M t p x]
    exact trace_value h b a W P p x
  obtain ⟨v,f⟩ := (energy P).limit h P
  refine ⟨v,fun L => ?_⟩
  obtain ⟨w,j⟩ := (combined P (L^2)).limit h P
  refine ⟨w,(conserved h b a W).law.balance d ?_⟩
  intro t p x
  rw [← d t p x]
  exact physical_square h b a W P f j p x

theorem stress_control : ∃ v : M.hierarchy.H.carrier,
    JointShell.Control (mass M) (jointData M.properties.1 v).atGate (Real.exp 6) := by
  obtain ⟨v,f⟩ := ward_measure M
  have j := ne_top_of_le_ne_top ((mass_reading M).finite_below 1)
    (measure_mono (Icc_subset_Iic_self (a:=0)))
  refine ⟨v,JointShell.suppression (mass_law M) j (D:=jointData M.properties.1 (point M))
    (mass_energy M) ?_⟩
  intro L _ _
  obtain ⟨w,r⟩ := f L
  exact ⟨jointData M.properties.1 w,r⟩

theorem no_massless : mass M {0} = 0 :=
  (stress_control M).choose_spec.zero

theorem no_massless_component : component M {0} = 0 :=
  (projection_zero M (measurableSet_singleton 0)).mpr (no_massless M)

theorem inverse_fourth :
    IntegrableOn (fun x => (x^4)⁻¹) (Ioc 0 1) (mass M) :=
  (stress_control M).choose_spec.inverse_fourth

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.ward_measure
#print axioms WilsonPublicCheck.Trace.stress_control
#print axioms WilsonPublicCheck.Trace.no_massless
#print axioms WilsonPublicCheck.Trace.no_massless_component
#print axioms WilsonPublicCheck.Trace.inverse_fourth
