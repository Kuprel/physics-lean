import checks.CheckTraceJoint
import checks.CheckTraceMass
import math.JointShellMarginal

/-!
# The mass and energy law in the selected Hilbert space

The vector obtained by shrinking a smooth centered trace, the joint
projections, and the Euclidean measure all belong to the same matched
model. The mass is the square root of the physical Minkowski square.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

def rest (p : Spacetime) := Real.sqrt (minkowskiSquare p)

theorem rest_meas : Measurable rest := by
  unfold rest minkowskiSquare time spatial
  fun_prop

def jointData (h : T.Reconstructed) (v : T.H.carrier) : JointShell.Data Spacetime where
  E := time
  P := spatial
  energy := (spectrum T).measurable
  momentum := by unfold spatial; fun_prop
  law := T.theory.energyMomentum.diagonal v
  finite := T.theory.energyMomentum.finite v
  cone := cone_ae h v

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

def point := (physical_vector M).choose

theorem shrinks : Tendsto (sharpStates M.hierarchy) atTop (𝓝 (point M)) :=
  (physical_vector M).choose_spec.1

abbrev joint := M.hierarchy.theory.energyMomentum.diagonal (point M)

theorem point_reads :
    JointShell.Reads (jointData M.properties.1 (point M)) M.tracePair :=
  fun t a => (physical_vector M).choose_spec.2 t a.le

theorem mass_energy :
    (joint M).map (fun p => (rest p,time p)) = JointShell.shells (mass M) := by
  let := RadialTrace.sigma (mass_reading M)
  exact JointShell.pair_law (point_reads M) (mass_law M)

theorem physical_mass : (joint M).map rest = JointShell.smoothed (mass M) := by
  let := RadialTrace.sigma (mass_reading M)
  exact JointShell.mass_law (point_reads M) (mass_law M)

def component (B : Set ℝ) :=
  M.hierarchy.theory.energyMomentum.projection (rest ⁻¹' B) (point M)

theorem projection_zero {B : Set ℝ} (b : MeasurableSet B) :
    component M B = 0 ↔ mass M B = 0 := by
  have j := PointSpectrum.zero_projection (rest_meas b) (valid M.hierarchy) (point M)
  change component M B = 0 ↔ joint M (rest ⁻¹' B) = 0 at j
  rw [j,← Measure.map_apply rest_meas b,physical_mass,JointShell.smoothed_null (mass_law M)]

theorem particle_norm (m : ℝ) :
    ‖component M {m}‖^2 = MassProfile.kernel 1 m * (mass M).real {m} := by
  have b := measurableSet_singleton m
  have j := PointSpectrum.project (P:=spectrum M.hierarchy) (rest_meas b) (point M)
  change ‖component M {m}‖^2 = (joint M).real (rest ⁻¹' {m}) at j
  rw [j,Measure.real,← Measure.map_apply rest_meas b,physical_mass,
    JointShell.smoothed_singleton,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (RadialTrace.kernel_nonneg _ _)]
  rfl

theorem component_fixed {B : Set ℝ} (b : MeasurableSet B) :
    M.hierarchy.theory.energyMomentum.projection (rest ⁻¹' B) (component M B) =
      component M B := by
  rw [component,← ContinuousLinearMap.comp_apply,M.hierarchy.theory.energyMomentum.intersection
    (rest_meas b) (rest_meas b),inter_self]

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.rest
#print axioms WilsonPublicCheck.Trace.rest_meas
#print axioms WilsonPublicCheck.Trace.jointData
#print axioms WilsonPublicCheck.Trace.point
#print axioms WilsonPublicCheck.Trace.shrinks
#print axioms WilsonPublicCheck.Trace.joint
#print axioms WilsonPublicCheck.Trace.point_reads
#print axioms WilsonPublicCheck.Trace.mass_energy
#print axioms WilsonPublicCheck.Trace.physical_mass
#print axioms WilsonPublicCheck.Trace.component
#print axioms WilsonPublicCheck.Trace.projection_zero
#print axioms WilsonPublicCheck.Trace.particle_norm
#print axioms WilsonPublicCheck.Trace.component_fixed
