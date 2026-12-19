import physics.Axioms
import math.ScatteringExample
import physics.ExperimentalConditions
import physics.ScatteringReadings

namespace Theory.ScatteringExample
noncomputable section
open Forces QEDScattering Emission SoftShell HigherSpin ScalarExchange Filter Topology
  TreePoles ScatteringReadings Axioms ExperimentalConditions

variable {ι : Type*} [Fintype ι] (k : Labels ι)

theorem example_frames :
    ∃ (d : ℝ × ℝ → Data (fun _ : Fin 4 => ℂ) ℝ) (r : ℝ × ℝ → Readings),
      A20 r ∧ ScatteringFrames labels 0 d r ∧
      Expansion (amplitude (r (0,0))) (3/10 + 3/10 * Complex.I) := by
  have h : Allowed labels :=
    ⟨(channel ![2,1,1,2]).null,(channel ![2,1,1,2]).shell,by intro i;fin_cases i <;>
      norm_num [labels,ScalarExchange.sign,Forces.vec4_2,Forces.vec4_3],(channel ![2,1,1,2]).away⟩
  have same (f : ℝ × ℝ) : factor (labels.move f) = factor labels := by
    have eq := (Gauge.soft_frame_invariance_at_iff 1 _ _).mpr
      (TreePoles.invariant examples.1) f.1 f.2
    simpa only [factor,line,Labels.move,Labels.weights,labels,soft,pow_one,
      Model.P,Model.weights,vec_rotate,show vec electromagnetic.q = HigherSpin.qUp from light] using eq
  let r := samples (factor labels)
  have diff : r none false ≠ 1/2 := by norm_num [r,samples,test]
  refine ⟨fun f => device (labels.move f),fun _ => r,fun _ _ _ _ => rfl,
    ⟨h.shell,h.sign,h.away,⟨false,diff⟩,fun f => ?_⟩,?_⟩
  · rw [show r = samples (factor (labels.move f)) from congrArg samples (same f).symm]
    exact ScatteringRun.of_calibration (calibrated _ (h.move rfl f) rfl)
  have sig := expansion (k := labels) (j := 0) (e := pol) (d := device labels)
    (r := r) h (calibrated _ h rfl)
  convert sig using 1
  simp only [r,soft,Fin.sum_univ_four,Labels.weights,labels,Function.comp_apply,
    electromagnetic,collision,ScalarExchange.sign,Forces.vec4_2,Forces.vec4_3]
  norm_num [decode,samples,test,mink,pol,vec,Forces.vec4_2,Forces.vec4_3]
  ring
end
end Theory.ScatteringExample
