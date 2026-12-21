import checks.CheckTraceScalarResidue
import checks.CheckWallSeedEquivalence

/-!
# A lightest trace particle fixes the scale of the wall tests

In the single-phase case the pure exponential can replace the full
mass reading in both versions of the criterion.
-/
namespace WilsonPublicCheck.MatchedModel
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
open Wilson WilsonResampling WilsonPairing Mirror
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open WallDifferences SideMirror UnsolvedTargets UnsolvedTargets.Infrared WallBessel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

variable (i : SpaceAxis)
open Motion

theorem particle_signal (h : Subsingleton M.hierarchy.Character)
    (z : Trace.component M {threshold M} ≠ 0) :
    0 < M.energyRate ∧ M.energyRate = threshold M ∧
    (Trace.mass M).real {M.energyRate} ≤
      9*M.energyRate^4 * (Energy.masses M).real {M.energyRate} := by
  have a := Trace.pure_edge M h z
  have p : 0 < M.energyRate := a.symm ▸ Trace.visible_gap M ((Trace.particle M).mp z)
  refine ⟨p,a,?_⟩
  simpa only [Trace.phase_pure M h,one_mul] using Trace.energy_residue M p le_rfl

theorem particle_reference (h : Subsingleton M.hierarchy.Character)
    (z : Trace.component M {threshold M} ≠ 0) :
    M.referenceTest i (fun t => Real.exp (-threshold M*t)) ↔
      ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x := by
  rw [← Trace.pure_edge M h z]
  exact (M.atom_reference i).trans (and_iff_left (Trace.pure_atom M h z))

theorem particle_seed (h : Subsingleton M.hierarchy.Character)
    (z : Trace.component M {threshold M} ≠ 0) :
    M.spectralTest i (fun t => Real.exp (-threshold M*t)) ↔
      ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x := by
  rw [← Trace.pure_edge M h z]
  exact (M.spectral_atom i).trans (and_iff_left (Trace.pure_atom M h z))

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.particle_signal
#print axioms WilsonPublicCheck.MatchedModel.particle_reference
#print axioms WilsonPublicCheck.MatchedModel.particle_seed
