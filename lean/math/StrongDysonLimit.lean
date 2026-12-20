import math.StrongContractions
import math.SchrodingerSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Strong convergence of the driven states

The generators may converge only pointwise on individual vectors.
A uniform bound on each compact time interval controls every
ordered integral and gives a common summable majorant.
-/
namespace Theory.SchrodingerMath.Series
noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
  {A : ι → ℝ → H →L[ℂ] H} {B : ℝ → H →L[ℂ] H}
  {C : ℝ}

theorem term_strong (r : ∀ i, Regular (A i))
    (s : ∀ u v, Tendsto (fun i => A i u v) L (𝓝 (B u v)))
    (a : ℝ) (x : H) (k : ℕ) (t : ℝ) (hc : 0 ≤ C)
    (b : ∀ i u, u ∈ uIcc a t → ‖A i u‖ ≤ C) :
    Tendsto (fun i => term (A i) a x k t) L (𝓝 (term B a x k t)) := by
  induction k generalizing t with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    simp only [term]
    let g (u : ℝ) := C * (|(u-a)*C|^k / k.factorial * ‖x‖)
    have hg : Continuous g := by unfold g; fun_prop
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence g
      (.of_forall fun i => ((r i).apply (term_cont a x (r i) k)).aestronglyMeasurable)
      (.of_forall fun i => ae_of_all _ fun u hu => ?_)
      (hg.intervalIntegrable a t) (ae_of_all _ fun u hu => ?_)
    · have e := uIoc_subset_uIcc hu
      refine ((A i u).le_of_opNorm_le (b i u e) _).trans (mul_le_mul_of_nonneg_left ?_ hc)
      exact estimate a x k u hc fun v hv => b i v (uIcc_subset_uIcc_left e hv)
    · have e := uIoc_subset_uIcc hu
      exact StrongContractions.moving (A := fun i => A i u)
        (fun i => (A i u).le_of_opNorm_le (b i u e))
        (ih u fun i v hv => b i v (uIcc_subset_uIcc_left e hv)) (s u _)

theorem solution_strong (r : ∀ i, Regular (A i))
    (s : ∀ u v, Tendsto (fun i => A i u v) L (𝓝 (B u v)))
    (a : ℝ) (x : H) (t : ℝ) (hc : 0 ≤ C)
    (b : ∀ i u, u ∈ uIcc a t → ‖A i u‖ ≤ C) :
    Tendsto (fun i => solution (A i) a x t) L (𝓝 (solution B a x t)) := by
  unfold solution
  apply tendsto_tsum_of_dominated_convergence
    ((Real.summable_pow_div_factorial |(t-a)*C|).mul_right ‖x‖)
  · exact fun k => term_strong r s a x k t hc b
  exact .of_forall fun i k => estimate a x k t hc (b i)

end
end Theory.SchrodingerMath.Series
