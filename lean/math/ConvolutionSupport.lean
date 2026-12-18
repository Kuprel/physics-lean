import math.GravitonMomentum
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Addition of possible readings

Independent samples arbitrarily near two support points have positive
joint weight. Hence every sum of support points is a support point of
the convolution, even if both singletons have zero probability.
-/
namespace Theory.ConvolutionSupport
noncomputable section
open MeasureTheory Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {μ ν : Measure H} [SFinite ν] {p q : H}

theorem add (hp : p ∈ μ.support) (hq : q ∈ ν.support) :
    p + q ∈ (μ ∗ ν).support := by
  have pair : (p,q) ∈ (μ.prod ν).support := by
    rw [Measure.mem_support_iff_forall]
    intro W hw
    rw [nhds_prod_eq] at hw
    obtain ⟨U,hu,V,hv,h⟩ := mem_prod_iff.mp hw
    apply lt_of_lt_of_le _ (measure_mono h)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos ((Measure.mem_support_iff_forall _).mp hp _ hu).ne'
      ((Measure.mem_support_iff_forall _).mp hq _ hv).ne'
  have c : Continuous (fun x : H × H => x.1 + x.2) := continuous_fst.add continuous_snd
  exact GravitonMomentum.support_map pair c c.measurable

end
end Theory.ConvolutionSupport
