import CheckReplicas
import checks.CheckSparseRay
import math.HalfPlaneLaplace

/-!
# Positive energy for centered stress insertions in the selected phase

A single real-time translate on the right of the product reads
the characteristic function of this state's physical energy law.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

abbrev label (T : Hierarchy C) := T.toLabel 4 T.centeredTrace

def state (T : Hierarchy C) (f : YangMills.TestFunction) :=
  (T.theory.fields.field (label T) f T.theory.fields.vacuum).val

abbrev law (T : Hierarchy C) (f : YangMills.TestFunction) := energyLaw T (state T f)

theorem law_finite (T : Hierarchy C) (f : YangMills.TestFunction) :
    IsFiniteMeasure (law T f) := by
  unfold law energyLaw
  infer_instance

theorem law_positive (h : T.Reconstructed) (b : T.TraceTest) (f : YangMills.TestFunction) :
    ∀ᵐ E ∂law T f, 0 < E := by
  have p := above_zero h (x := state T f) (b.centered f)
  exact (ae_map_iff (show AEMeasurable time _ from (spectrum T).measurable.aemeasurable)
    measurableSet_Ioi).mpr p

theorem law_above (h : T.Reconstructed) (b : T.TraceTest) (f : YangMills.TestFunction)
    {m : ℝ} (d : Disjoint (operatorEnergies T) (Ioo 0 m)) :
    ∀ᵐ E ∂law T f, m ≤ E := by
  rw [generator_spectrum h] at d
  filter_upwards [law_positive h b f,Measure.support_mem_ae (μ := law T f)] with E e k
  exact le_of_not_gt fun l => Set.disjoint_left.mp d (support_subset T (state T f) k) ⟨e,l⟩

theorem self_adjoint (P : Phases T) : T.theory.adjointLabel (label T) = label T := by
  have b := (P.source T.selected).centeredAdjoint
  rwa [(P.source T.selected).commonAdjoint] at b

def tests (f : YangMills.TestFunction) : Fin 2 → YangMills.TestFunction := ![conjugateTest f,f]

theorem expectation_shift (h : T.Reconstructed) (P : Phases T) (f : YangMills.TestFunction)
    (t : ℝ) : T.theory.fields.vacuumExpectation (fun _ : Fin 2 => label T)
      (shiftedTests 1 t (tests f)) = charFun (law T f) t := by
  let w : Word T := [(label T,f)]
  rw [law,time_coefficient h]
  change _ = ⟪(T.theory.fields.vector w).val,
    T.theory.translations.operator (WilsonTime.along (- -t)) (T.theory.fields.vector w).val⟫_ℂ
  rw [neg_neg,translation_word T.theory h.axioms (translations_selected P),
    adjointWord_eq h.axioms]
  have q := shifted_word T.theory [(label T,conjugateTest f)] w t
  have a : adjointWord T.theory w = [(label T,conjugateTest f)] := by
    simp [adjointWord,w,self_adjoint P]
  rw [a,expectation,← q]
  rfl

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.label
#print axioms WilsonPublicCheck.Trace.state
#print axioms WilsonPublicCheck.Trace.law
#print axioms WilsonPublicCheck.Trace.law_finite
#print axioms WilsonPublicCheck.Trace.law_positive
#print axioms WilsonPublicCheck.Trace.law_above
#print axioms WilsonPublicCheck.Trace.self_adjoint
#print axioms WilsonPublicCheck.Trace.tests
#print axioms WilsonPublicCheck.Trace.expectation_shift
