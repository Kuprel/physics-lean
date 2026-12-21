import checks.CheckGapPhaseAxis
import math.ChargeKernel
import math.ChargeComponents

/-!
# An energy estimate for every real smearing in the selected sector

Apply the diagonal bound to the difference of two consecutive kernels.
The constant depends only on the integrated absolute test function.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Stress
variable (U : Insertion T) (P : Phases T) (i : T.Character)

open TraceHeat ChargeDecay MassLaplace
open Trace (complexify)

theorem selected_reading (h : T.Reconstructed) (f : 𝓢(Spacetime,ℝ)) :
    LaplaceTests.Represents (TraceHeat.reading (U.pairKernel P) f)
      (U.law (complexify f)) := by
  have : IsFiniteMeasure (U.law (complexify f)) := by unfold Insertion.law energyLaw; infer_instance
  have q := U.nonnegative h (complexify f)
  refine ⟨q,fun _ p => TraceHeat.finite q p.le,?_⟩
  intro t p
  rw [U.smeared h P f p,Insertion.law,energyLaw,
    integral_map (show Measurable time from (spectrum T).measurable).aemeasurable (by fun_prop)]

theorem drop_le (h : T.Reconstructed) (f : 𝓢(Spacetime,ℝ))
    {s t : ℝ} (p : 0 < s) (b : s ≤ t) :
    TraceHeat.reading (U.pairKernel P) f s - TraceHeat.reading (U.pairKernel P) f t ≤
      (axisPair U T.selected s - axisPair U T.selected t) * (∫ x, |f x|)^2 := by
  have a := U.bounded h P p
  have j := U.bounded h P (p.trans_le b)
  rw [TraceHeat.reading,TraceHeat.reading,← pair_sub a j]
  apply diagonal_bound (bounded_sub a j)
  · intro l
    rw [pair_sub a j,sub_nonneg]
    exact (selected_reading U P h l).positive.antitone p (p.trans_le b) b
  intro z
  rw [Pi.sub_apply,U.centered_kernel h P p,U.centered_kernel h P (p.trans_le b)]
  exact le_of_eq (congrArg₂ (· - ·) (phase_origin U P T.selected p)
    (phase_origin U P T.selected (p.trans_le b)))

include P in
theorem smear_gap (h : T.Reconstructed) {m : ℝ}
    (q : Antitone (scaledDrop m (axisPair U T.selected))) (f : 𝓢(Spacetime,ℝ)) :
    U.law (complexify f) (Ioo 0 m) = 0 := by
  refine bounded_gap (selected_reading U P h f)
    (B:=scaledDrop m (axisPair U T.selected) 0 * (∫ x, |f x|)^2)
    (Eventually.of_forall fun n => ?_).frequently
  have d := drop_le U P h f (by positivity : 0 < (n+1:ℝ))
    (show (n+1:ℝ) ≤ (↑(n+1:ℕ)+1:ℝ) by rw [Nat.cast_succ]; linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_right (q (Nat.zero_le n)) (sq_nonneg _))
  rw [scaledDrop,scaledDrop,defect,defect,mul_assoc]
  exact mul_le_mul_of_nonneg_left d (Real.exp_pos _).le

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.selected_reading
#print axioms WilsonPublicCheck.Charge.drop_le
#print axioms WilsonPublicCheck.Charge.smear_gap
