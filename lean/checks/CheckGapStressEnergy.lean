import checks.CheckGapPhaseTransfer
import checks.CheckGapStressTest

/-!
# An exact energy exclusion for the local energy-density field

The claim concerns states created by this single label. It does not
assume that they span the full Hilbert space.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Real ChargeDecay MassLaplace
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

open Trace (complexify complexify_eq)

def density (T : Hierarchy C) := minkowskiStress T timeAxis timeAxis

def created (T : Hierarchy C) (f : YangMills.TestFunction) :=
  (T.theory.fields.field (density T) f T.theory.fields.vacuum).val

def excludes (T : Hierarchy C) (m : ℝ) :=
  ∀ f, energyLaw T (created T f) (Ioo 0 m) = 0

theorem energy_label (P : Phases T) : (Stress.energy P).lab = density T := by
  simp [Stress.Insertion.lab,Stress.energy,density,minkowskiStress,wickAxis]

theorem split_real (f : YangMills.TestFunction) :
    ∃ a b : 𝓢(Spacetime,ℝ), f = complexify a + Complex.I • complexify b := by
  refine ⟨SchwartzMap.postcompCLM (Complex.reCLM : ℂ →L[ℝ] ℝ) f,
    SchwartzMap.postcompCLM (Complex.imCLM : ℂ →L[ℝ] ℝ) f,?_⟩
  apply SchwartzMap.ext
  intro x
  change f x = ((f x).re:ℂ) + Complex.I * ((f x).im:ℂ)
  rw [mul_comm,Complex.re_add_im]

theorem of_real_tests {m : ℝ}
    (h : ∀ f, energyLaw T (created T (complexify f)) (Ioo 0 m) = 0) : excludes T m := by
  intro f
  obtain ⟨a,b,rfl⟩ := split_real f
  have e : created T (complexify a + Complex.I • complexify b) =
      created T (complexify a) + Complex.I • created T (complexify b) := by
    rw [created,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
    rfl
  rw [e,energyLaw_null_iff measurableSet_Ioo,map_add,map_smul,
    (energyLaw_null_iff measurableSet_Ioo _).mp (h a),
    (energyLaw_null_iff measurableSet_Ioo _).mp (h b),smul_zero,add_zero]

theorem density_exclusion : excludes M.hierarchy M.energyRate := by
  rcases M.energyRate_nonneg.eq_or_lt with e|p
  · intro f
    rw [← e,Ioo_self,measure_empty]
  obtain ⟨P⟩ := M.refinement.continuum.vacuumSectors
  apply of_real_tests
  intro f
  have h := smear_gap (Stress.energy P) P M.properties.1 (phase_rate M p P _) f
  unfold Stress.Insertion.law Stress.Insertion.state at h
  rw [energy_label] at h
  exact h

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.density
#print axioms WilsonPublicCheck.Charge.created
#print axioms WilsonPublicCheck.Charge.excludes
#print axioms WilsonPublicCheck.Charge.energy_label
#print axioms WilsonPublicCheck.Charge.split_real
#print axioms WilsonPublicCheck.Charge.of_real_tests
#print axioms WilsonPublicCheck.Charge.density_exclusion
