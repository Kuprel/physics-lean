import checks.CheckTraceJoint

/-!
# Time-smeared vectors for Hermitian stress insertions

The test may have a nonzero vacuum component. Nonnegative energy
suffices for recovering the spectral integral at positive height.
-/
namespace WilsonPublicCheck.Stress
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

structure Insertion (T : Hierarchy C) where
  val : T.Field 4
  fixed : T.theory.adjointLabel (T.toLabel 4 val) = T.toLabel 4 val

def energy (P : Phases T) : Insertion T := by
  refine ⟨T.stress timeAxis timeAxis,?_⟩
  have h := (P.source T.selected).stressAdjoint timeAxis timeAxis
  rw [(P.source T.selected).commonAdjoint] at h
  simpa [minkowskiStress,wickAxis] using h

def combined (P : Phases T) (c : ℝ) : Insertion T := by
  refine ⟨T.centeredTrace + (c:ℂ) • (energy P).val,?_⟩
  rw [map_add,map_smul,map_add,map_smulₛₗ,Trace.self_adjoint P,(energy P).fixed]
  simp

namespace Insertion
variable (U : Insertion T)

abbrev lab := T.toLabel 4 U.val

def state (f : YangMills.TestFunction) :=
  (T.theory.fields.field U.lab f T.theory.fields.vacuum).val

abbrev law (f : YangMills.TestFunction) := energyLaw T (U.state f)

theorem nonnegative (h : T.Reconstructed) (f : YangMills.TestFunction) :
    ∀ᵐ E ∂U.law f, 0 ≤ E := by
  apply (ae_map_iff (show AEMeasurable time _ from (spectrum T).measurable.aemeasurable)
    measurableSet_Ici).mpr
  filter_upwards [cone_ae h (U.state f)] with p hp
  exact (norm_nonneg _).trans hp

abbrev labels := fun _ : Fin 2 => U.lab

def wave (P : Phases T) (r : ℝ) (x : Points 2) :=
  (P.source T.selected).wave 2 (complexShift r (stepTime 1) x) (spatialPoints x) U.labels

abbrev surface (P : Phases T) := (P.source T.selected).surface 2 U.labels

theorem regular (h : T.Reconstructed) (P : Phases T) :
    TemperedRay.Law (U.wave P) (velocities (stepTime 1)) (U.surface P) := by
  obtain ⟨v,e⟩ := h.represents (⟨4,U.val⟩ : T.Tag)
  have eq : U.labels = Sparse.fields T (fun _ : Fin 2 => v) := by
    funext i
    exact (congrArg (fun z : T.Tag => T.toLabel z.1 z.2) e).symm
  unfold wave surface
  rw [eq]
  exact Sparse.ray_law P T.selected _ _ Trace.steps

theorem shifted (h : T.Reconstructed) (P : Phases T) (f : YangMills.TestFunction)
    (t : ℝ) : T.theory.fields.vacuumExpectation U.labels
      (shiftedTests 1 t (Trace.tests f)) = charFun (U.law f) t := by
  let w : Word T := [(U.lab,f)]
  rw [law,time_coefficient h]
  change _ = ⟪(T.theory.fields.vector w).val,
    T.theory.translations.operator (WilsonTime.along (- -t)) (T.theory.fields.vector w).val⟫_ℂ
  rw [neg_neg,translation_word T.theory h.axioms (translations_selected P),
    adjointWord_eq h.axioms]
  have q := shifted_word T.theory [(U.lab,conjugateTest f)] w t
  have a : adjointWord T.theory w = [(U.lab,conjugateTest f)] := by
    simp [adjointWord,w,lab,U.fixed]
  rw [a,expectation,← q]
  rfl

theorem boundary (P : Phases T) (f : YangMills.TestFunction)
    (q : JointTest 2) (e : ∀ x, q x = tensorTest (Trace.tests f) x) (t : ℝ) :
    U.surface P (SchwartzMoves.move (t • velocities (stepTime 1)) q) =
      T.theory.fields.vacuumExpectation U.labels (shiftedTests 1 t (Trace.tests f)) := by
  obtain ⟨l,b,a⟩ := (P.source T.selected).tensor _ U.labels (shiftedTests 1 t (Trace.tests f))
  have g : SchwartzMoves.move (t • velocities (stepTime 1)) q = l :=
    SchwartzMap.ext fun x => (move_tensor _ _ e _ _ x).trans (b x).symm
  rw [g,surface,a,P.selectedTheory]

theorem recovered (h : T.Reconstructed) (P : Phases T)
    (f : YangMills.TestFunction) {r : ℝ} (p : 0 < r) :
    (∫ x, U.wave P r x * tensorTest (Trace.tests f) x) =
    (TraceHeat.value (U.law f) r : ℂ) := by
  have : IsFiniteMeasure (U.law f) := by unfold law energyLaw; infer_instance
  obtain ⟨q,e,_⟩ := (P.source T.selected).tensor _ U.labels (Trace.tests f)
  have a := U.regular h P
  have v := TraceHeat.recover (U.nonnegative h f) (a.tested q)
    (fun z hz => by
      have t := a.boundary q z hz
      rw [U.boundary P f q e,U.shifted h P] at t
      exact t) p
  simpa only [TemperedRay.pair,zero_smul,add_zero,e] using v

end Insertion

end
end WilsonPublicCheck.Stress

#print axioms WilsonPublicCheck.Stress.Insertion
#print axioms WilsonPublicCheck.Stress.energy
#print axioms WilsonPublicCheck.Stress.combined
#print axioms WilsonPublicCheck.Stress.Insertion.lab
#print axioms WilsonPublicCheck.Stress.Insertion.state
#print axioms WilsonPublicCheck.Stress.Insertion.law
#print axioms WilsonPublicCheck.Stress.Insertion.nonnegative
#print axioms WilsonPublicCheck.Stress.Insertion.labels
#print axioms WilsonPublicCheck.Stress.Insertion.wave
#print axioms WilsonPublicCheck.Stress.Insertion.surface
#print axioms WilsonPublicCheck.Stress.Insertion.regular
#print axioms WilsonPublicCheck.Stress.Insertion.shifted
#print axioms WilsonPublicCheck.Stress.Insertion.boundary
#print axioms WilsonPublicCheck.Stress.Insertion.recovered
