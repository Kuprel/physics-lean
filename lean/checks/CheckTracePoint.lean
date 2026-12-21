import checks.CheckTraceKernel
import math.TraceCluster
import math.PointContinuity

/-!
# A point insertion in the selected Hilbert space

An imaginary displacement by one half at both ends lets the real test
width shrink to zero in norm. The state uses the same spectral projections
as the reconstructed translations.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open TraceHeat PointSpectrum

theorem valid (T : Hierarchy C) : Valid (spectrum T) :=
  ⟨T.theory.energyMomentum.finite,T.theory.energyMomentum.univ⟩

def halfStep : Weight Spacetime where
  val p := Real.exp (-(max 0 (time p))/2)
  meas := by unfold time; fun_prop
  mem p := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by
    linarith [le_max_left (0:ℝ) (time p)])⟩

theorem half_square {p : Spacetime} (c : p ∈ forwardCone) :
    (halfStep.val p)^2 = Real.exp (-time p) := by
  change Real.exp _ ^2 = _
  rw [sq,← Real.exp_add,max_eq_right ((norm_nonneg (spatial p)).trans c)]
  congr 1
  ring

def smoothState (T : Hierarchy C) (f : 𝓢(Spacetime,ℝ)) :=
  (valid T).apply halfStep (state T (complexify f))

theorem smooth_sub (T : Hierarchy C) (f g : 𝓢(Spacetime,ℝ)) :
    smoothState T (f-g) = smoothState T f - smoothState T g := by
  have a : complexify (f-g) = complexify f - complexify g := by
    apply SchwartzMap.ext
    intro x
    simp [complexify_eq]
  unfold smoothState state
  rw [a,map_sub,LinearMap.sub_apply,← (valid T).sub]
  rfl

theorem smeared_law (h : T.Reconstructed) (b : T.TraceTest) (P : Phases T)
    (f : 𝓢(Spacetime,ℝ)) {r : ℝ} (p : 0 < r) :
    TraceHeat.reading (kernel P) f r =
    ∫ z, Real.exp (-r * time z) ∂T.theory.energyMomentum.diagonal (state T (complexify f)) := by
  have a := regular h P
  obtain ⟨A,e⟩ := a.strip _ p
  rw [TraceHeat.reading,kernel,real_pair (a.regular _ p) ⟨A,e _ le_rfl⟩,test_eq,
    tensor_formula h b P _ p,Complex.ofReal_re,TraceHeat.value,law,energyLaw,
    integral_map (show Measurable time from (spectrum T).measurable).aemeasurable (by fun_prop)]

theorem smooth_norm (h : T.Reconstructed) (b : T.TraceTest) (P : Phases T)
    (f : 𝓢(Spacetime,ℝ)) :
    ‖smoothState T f‖^2 = TraceHeat.reading (kernel P) f 1 := by
  rw [smoothState,(valid T).integral,smeared_law h b P f zero_lt_one]
  apply integral_congr_ae
  filter_upwards [cone_ae h (state T (complexify f))] with p hp
  rw [half_square hp,neg_one_mul]

def sharpStates (T : Hierarchy C) (i : ℕ) := smoothState T (probe 0 i)

theorem point_limit (h : T.Reconstructed) (b : T.TraceTest) (P : Phases T) :
    ∃ v, Tendsto (sharpStates T) atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchy_of_squares
  refine (differences ((zero_data h b P).regular 1 zero_lt_one) 0).congr fun i => ?_
  rw [sharpStates,sharpStates,← smooth_sub,smooth_norm h b P]

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.valid
#print axioms WilsonPublicCheck.Trace.halfStep
#print axioms WilsonPublicCheck.Trace.half_square
#print axioms WilsonPublicCheck.Trace.smoothState
#print axioms WilsonPublicCheck.Trace.smooth_sub
#print axioms WilsonPublicCheck.Trace.smeared_law
#print axioms WilsonPublicCheck.Trace.smooth_norm
#print axioms WilsonPublicCheck.Trace.sharpStates
#print axioms WilsonPublicCheck.Trace.point_limit
