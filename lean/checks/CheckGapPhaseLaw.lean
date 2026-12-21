import checks.CheckWardSmoothed

/-!
# The energy law of a physical label in any phase

Each phase supplies its own Hilbert space. Only the physical label
and its adjoint are common to the different spaces.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

variable {H : HilbertSpace} {L : FieldLabels} {A : WightmanTheory H L}

theorem cone (h : A.Axioms) (v : H.carrier) :
    ∀ᵐ p ∂A.energyMomentum.diagonal v, p ∈ forwardCone := by
  have c : IsClosed forwardCone := by
    unfold forwardCone time spatial
    apply isClosed_le <;> fun_prop
  rw [ae_iff]
  change A.energyMomentum.diagonal v forwardConeᶜ = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero,A.energyMomentum.diagonalIdentity c.measurableSet.compl,
    h.w0.positiveEnergy,zero_apply,inner_zero_right]

def marginal (A : WightmanTheory H L) (v : H.carrier) :=
  (A.energyMomentum.diagonal v).map time

theorem nonnegative (h : A.Axioms) (v : H.carrier) :
    ∀ᵐ t ∂marginal A v, 0 ≤ t := by
  have m : Measurable time := by unfold time; fun_prop
  exact (ae_map_iff m.aemeasurable measurableSet_Ici).mpr
    ((cone h v).mono fun p e => (norm_nonneg _).trans e)

theorem characteristic (h : A.Axioms) (v : H.carrier) (t : ℝ) :
    charFun (marginal A v) t = ⟪v,A.translations.operator (WilsonTime.along t) v⟫_ℂ := by
  have m : Measurable time := by unfold time; fun_prop
  rw [← h.w0.spectralRepresentation,charFun_apply_real,marginal,integral_map
    m.aemeasurable (by fun_prop)]
  unfold charFun
  apply integral_congr_ae
  filter_upwards with p
  simp only [WilsonTime.along,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,
    Complex.ofReal_mul]
  rfl

open Stress
variable (U : Insertion T) (P : Phases T) (i : T.Character)

abbrev phase := (P.phaseTheory i).2

def state (f : YangMills.TestFunction) :=
  ((phase P i).fields.field U.lab f (phase P i).fields.vacuum).val

def law (f : YangMills.TestFunction) := marginal (phase P i) (state U P i f)

theorem phase_shift (f : YangMills.TestFunction) (t : ℝ) :
    (phase P i).fields.vacuumExpectation U.labels (shiftedTests 1 t (Trace.tests f)) =
    charFun (law U P i f) t := by
  let w : FieldWord T.labels := [(U.lab,f)]
  have h := (P.source i).axioms
  have b : (phase P i).adjointLabel U.lab = U.lab := by
    rw [phase,(P.source i).commonAdjoint]
    exact U.fixed
  rw [law,characteristic h]
  change _ = ⟪((phase P i).fields.vector w).val,(phase P i).translations.operator
    (WilsonTime.along t) ((phase P i).fields.vector w).val⟫_ℂ
  rw [translation_word (phase P i) h (P.source i).translations,adjointWord_eq h]
  have q := shifted_word (phase P i) [(U.lab,conjugateTest f)] w t
  have a : adjointWord (phase P i) w = [(U.lab,conjugateTest f)] := by
    simp [adjointWord,w,b]
  rw [a,expectation,← q]
  rfl

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.cone
#print axioms WilsonPublicCheck.Charge.marginal
#print axioms WilsonPublicCheck.Charge.nonnegative
#print axioms WilsonPublicCheck.Charge.characteristic
#print axioms WilsonPublicCheck.Charge.phase
#print axioms WilsonPublicCheck.Charge.state
#print axioms WilsonPublicCheck.Charge.law
#print axioms WilsonPublicCheck.Charge.phase_shift
