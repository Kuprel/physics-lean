import math.FluxHole
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# First variation of a moving disk

The derivative splits into the change in radius and the change
in center. The compact parameter region gives a uniform bound.
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Topology

def path (p : ℂ) (s : ℝ) (z : ℂ) := outer s • z + shift s p
def speed (p : ℂ) (s : ℝ) (z : ℂ) :=
  (1 / (2 * outer s)) • z + ((outer s - s * (1/(2*outer s))) / outer s^2) • p

def moving (f : ℂ → ℂ) (p : ℂ) (s : ℝ) := ∫ z : ℂ in ball 0 1, f (path p s z)

theorem path_rate (p : ℂ) {s : ℝ} (hs : -1 < s) (z : ℂ) :
    HasDerivAt (fun t => path p t z) (speed p s z) s := by
  have h : 0 < 1+s := by linarith
  have a : HasDerivAt outer (1 / (2 * outer s)) s :=
    ((hasDerivAt_id' s).const_add 1).sqrt h.ne'
  have t : outer s ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  simpa only [path,speed,shift,Pi.div_apply,one_mul] using!
    (a.smul_const z).add (((hasDerivAt_id' s).div a t).smul_const p)

theorem path_cont (p : ℂ) (s : ℝ) : Continuous (path p s) := by
  unfold path
  fun_prop

theorem moving_rate (f : ℂ → ℂ) (hc : ContDiff ℝ 1 f) (p : ℂ) :
    HasDerivAt (moving f p)
      (∫ z : ℂ in ball 0 1, fderiv ℝ f z ((1/2:ℝ) • z + p)) 0 := by
  let F (s : ℝ) (z : ℂ) := f (path p s z)
  let G (s : ℝ) (z : ℂ) := fderiv ℝ f (path p s z) (speed p s z)
  have cf := hc.continuous
  have cg := hc.continuous_fderiv (by simp)
  have c (s : ℝ) : Continuous (G s) := by
    unfold G speed
    exact (cg.comp (path_cont p s)).clm_apply (by fun_prop)
  let I := Set.Icc (-(1/2):ℝ) (1/2)
  have b : ContinuousOn (fun w : ℝ × ℂ => G w.1 w.2) (I ×ˢ closedBall 0 1) := by
    intro w hw
    have l : -(1/2:ℝ) ≤ w.1 := hw.1.1
    have r : outer w.1 ≠ 0 := (Real.sqrt_pos.mpr (by linarith : 0 < 1+w.1)).ne'
    have a : ContinuousAt outer w.1 := by unfold outer; fun_prop
    apply ContinuousAt.continuousWithinAt
    have t : ContinuousAt (fun u : ℝ × ℂ => outer u.1) w := a.comp continuousAt_fst
    unfold G speed path shift
    exact (cg.continuousAt.comp (by fun_prop (disch := first | exact r | positivity))).clm_apply
      (by fun_prop (disch := first | exact r | positivity))
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) 1)).exists_bound_of_continuousOn b
  have t : HasDerivAt (moving f p) (∫ z in ball (0:ℂ) 1, G 0 z) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (bound := fun _ => C)
      (show I ∈ 𝓝 0 from Icc_mem_nhds (by norm_num) (by norm_num))
      (.of_forall fun s => (cf.comp (path_cont p s)).aestronglyMeasurable)
      (integrable_ball (cf.comp (path_cont p 0)) _ _)
      (c 0).aestronglyMeasurable ?_
      (integrable_ball (continuous_const (y := C)) _ _) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact fun s hs => hC (s,z) ⟨hs,ball_subset_closedBall hz⟩
    exact .of_forall fun z s hs => (hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (path_rate p (by linarith [show -(1/2:ℝ) ≤ s from hs.1]) z)
  simpa only [G, path,speed,shift,outer,add_zero,Real.sqrt_one,zero_div,zero_smul,
    one_smul,zero_mul,sub_zero,one_pow,div_one,mul_one] using t

end
end Theory.Droplet.Flux
