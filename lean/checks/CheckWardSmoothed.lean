import checks.CheckWardInsertion

/-!
# A sharp stress insertion with a possible vacuum component

At positive height the translated state reads the same two-point
kernel as the field. Arbitrary smooth differences allow the two
probes to shrink independently.
-/
namespace WilsonPublicCheck.Stress
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

namespace Insertion
open TraceHeat PointSpectrum
open Trace (valid halfStep complexify complexify_eq probe_translate half_square sampleState sampling
  attenuation att_smooth split_sample diagonal_difference real_bounded real_pair test_eq)
variable (U : Insertion T)

def pairKernel (P : Phases T) (r : ℝ) := Trace.realKernel (U.wave P r)

theorem bounded (h : T.Reconstructed) (P : Phases T) {r : ℝ} (p : 0 < r) :
    Bounded (U.pairKernel P r) := by
  have a := U.regular h P
  obtain ⟨A,e⟩ := a.strip _ p
  exact real_bounded (a.regular _ p) ⟨A,e _ le_rfl⟩

theorem smeared (h : T.Reconstructed) (P : Phases T)
    (f : 𝓢(Spacetime,ℝ)) {r : ℝ} (p : 0 < r) :
    TraceHeat.reading (U.pairKernel P) f r =
    ∫ z, Real.exp (-r * time z) ∂T.theory.energyMomentum.diagonal (U.state (complexify f)) := by
  have a := U.regular h P
  obtain ⟨A,e⟩ := a.strip _ p
  rw [TraceHeat.reading,pairKernel,real_pair (a.regular _ p) ⟨A,e _ le_rfl⟩,test_eq,
    U.recovered h P _ p,Complex.ofReal_re,TraceHeat.value,law,energyLaw,
    integral_map (show Measurable time from (spectrum T).measurable).aemeasurable (by fun_prop)]

theorem sub (f g : 𝓢(Spacetime,ℝ)) :
    U.state (complexify (f-g)) = U.state (complexify f) - U.state (complexify g) := by
  have a : complexify (f-g) = complexify f - complexify g := by
    apply SchwartzMap.ext
    intro x
    simp [complexify_eq]
  unfold state
  rw [a,map_sub,LinearMap.sub_apply]
  rfl

theorem translate (h : T.Reconstructed) (P : Phases T) (z : Spacetime) (i : ℕ) :
    T.theory.translations.operator z (U.state (complexify (probe 0 i))) =
    U.state (complexify (probe z i)) := by
  let A := T.theory.poincare
  have a : A.onTests (A.pureTranslation z) (complexify (probe 0 i)) =
      complexify (probe z i) := by
    apply SchwartzMap.ext
    intro x
    rw [A.pullback,(A.translationCoordinates z).1,(A.translationCoordinates z).2,
      inv_one,complexify_eq,complexify_eq,← probe_translate z x i]
    rfl
  let w : Word T := [(U.lab,complexify (probe 0 i))]
  change T.theory.translations.operator z (T.theory.fields.vector w).val = _
  rw [translation_word T.theory h.axioms (translations_selected P)]
  change U.state (A.onTests (A.pureTranslation z) (complexify (probe 0 i))) = _
  rw [a]

def vectors (i : ℕ) := (valid T).apply halfStep (U.state (complexify (probe 0 i)))

theorem norm_diff (h : T.Reconstructed) (P : Phases T) (i j : ℕ) :
    ‖U.vectors i - U.vectors j‖^2 =
      TraceHeat.reading (U.pairKernel P) (probe 0 i - probe 0 j) 1 := by
  rw [vectors,vectors,← (valid T).sub,← U.sub,(valid T).integral,U.smeared h P _ zero_lt_one]
  apply integral_congr_ae
  filter_upwards [cone_ae h (U.state (complexify (probe 0 i - probe 0 j)))] with p hp
  rw [half_square hp,neg_one_mul]

theorem limit (h : T.Reconstructed) (P : Phases T) :
    ∃ v, Tendsto U.vectors atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchy_of_squares
  refine (differences (U.bounded h P zero_lt_one) 0).congr fun i => ?_
  exact (U.norm_diff h P i.1 i.2).symm

end Insertion

end
end WilsonPublicCheck.Stress

#print axioms WilsonPublicCheck.Stress.Insertion.pairKernel
#print axioms WilsonPublicCheck.Stress.Insertion.bounded
#print axioms WilsonPublicCheck.Stress.Insertion.smeared
#print axioms WilsonPublicCheck.Stress.Insertion.sub
#print axioms WilsonPublicCheck.Stress.Insertion.translate
#print axioms WilsonPublicCheck.Stress.Insertion.vectors
#print axioms WilsonPublicCheck.Stress.Insertion.norm_diff
#print axioms WilsonPublicCheck.Stress.Insertion.limit
