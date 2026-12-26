import Mathlib
import math.Irreducible

/-!
# From pointwise continuity to strong continuity on an L² sphere

The norm constraint lets us use a fixed integrable majorant for a
truncation of the squared sum. The parallelogram identity controls
the difference. No common majorant for the orbit itself is needed.
-/
namespace Theory.L2Orbit
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {X P H : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  [MeasurableSpace P] {μ : Measure P} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem norm_square (f : Lp H 2 μ) : ‖f‖^2 = ∫ p, ‖f p‖^2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re]
  · exact integral_congr_ae (ae_of_all _ (fun _ => inner_self_eq_norm_sq _))
  · exact L2.integrable_inner f f

theorem continuous (V : X → Lp H 2 μ) (f : X → P → H)
    (rep : ∀ x, ⇑(V x) =ᵐ[μ] f x) (point : ∀ᵐ p ∂μ, Continuous (fun x => f x p))
    (norm : ∀ x y, ‖V x‖^2 = ‖V y‖^2) : Continuous V := by
  have mem (x) : MemLp (f x) 2 μ := (Lp.memLp _).ae_eq (rep x)
  have sq (x) : Integrable (fun p => ‖f x p‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (mem x).aestronglyMeasurable).mp (mem x)
  have size (x) : (∫ p, ‖f x p‖^2 ∂μ) = ‖V x‖^2 := by
    rw [norm_square]
    exact integral_congr_ae ((rep x).mono fun _ e => congrArg (fun z => ‖z‖^2) e.symm)
  apply continuous_iff_continuousAt.mpr
  intro a
  let b (p) := 4 * ‖f a p‖^2
  let w (x) (p) := min (‖f x p + f a p‖^2) (b p)
  have hi : Integrable b μ := (sq a).const_mul 4
  have sum (x) : MemLp (fun p => f x p + f a p) 2 μ := (mem x).add (mem a)
  have sqsum (x) := (memLp_two_iff_integrable_sq_norm (sum x).aestronglyMeasurable).mp (sum x)
  have wi (x) : Integrable (w x) μ := (sqsum x).inf hi
  have cw : Continuous (fun x => ∫ p, w x p ∂μ) := by
    refine continuous_of_dominated (bound := b) (fun x => (wi x).aestronglyMeasurable) ?_ hi ?_
    · intro x
      filter_upwards with p
      have pos : 0 ≤ w x p := by unfold w b; positivity
      rw [Real.norm_of_nonneg pos]
      exact min_le_right _ _
    · filter_upwards [point] with p hp
      exact (((hp.add continuous_const).norm.pow 2).min continuous_const)
  have value : (∫ p, w a p ∂μ) = 4 * ‖V a‖^2 := by
    rw [← size,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [w,b,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num,min_self]
  have bound (x) : (∫ p, w x p ∂μ) ≤ ‖V x + V a‖^2 := by
    refine (integral_mono (wi x) (sqsum x) (fun _ => min_le_left _ _)).trans_eq ?_
    rw [norm_square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (V x) (V a),rep x,rep a] with p hp hx hy
    rw [hp,Pi.add_apply,hx,hy]
  have h := tendsto_const_nhds (x := 4 * ‖V a‖^2) |>.sub (cw.tendsto a)
  rw [value,sub_self] at h
  have hs : Tendsto (fun x => ‖V x - V a‖^2) (𝓝 a) (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) _ h
    intro x
    have e := parallelogram_law_with_norm ℂ (V x) (V a)
    linarith only [e,bound x,norm x a]
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    hs.sqrt

end
end Theory.L2Orbit
