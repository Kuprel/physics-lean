import math.PhotonAxis

/-!
# Spacelike test pairs and derivatives

Moving only the time coordinate gives the exact distance to a point
of the null cone in the coordinate sup norm. At that point a smooth
test vanishing at causal separation has zero derivative as well. This
allows separated supports to touch in their closures.
-/
namespace Theory.MaxwellReadings.LightKernel
noncomputable section
open SpinFrame ScalarField Filter Topology Metric LineDeriv
open scoped SchwartzMap

abbrev Scalar := 𝓢(Four,ℂ)

def gap (x : Four) := radius x - |x 0|

def shift (x : Four) (a : ℝ) : Four :=
  (if x 0 < 0 then -a else a) • Pi.single 0 (1:ℝ)

theorem radius_nonneg (x : Four) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem gap_bound {x : Four} (h : 0 < SpinStatistics.interval x) :
    0 < gap x ∧ gap x ^ 2 ≤ SpinStatistics.interval x := by
  have t := radius_nonneg x
  have hr : |x 0| < radius x := by
    nlinarith [distance x,sq_abs (x 0)]
  unfold gap
  exact ⟨sub_pos.mpr hr,by
    nlinarith [distance x,sq_abs (x 0),mul_le_mul_of_nonneg_right hr.le (abs_nonneg (x 0))]⟩

theorem shift_norm (x : Four) (a : ℝ) : ‖shift x a‖ = |a| := by
  rw [shift,norm_smul,Pi.norm_single]
  split <;> simp [Real.norm_eq_abs]

theorem shift_eval (x : Four) {a : ℝ} (ha : 0 ≤ a) :
    SpinStatistics.interval (x + shift x a) = radius x ^ 2 - (|x 0|+a)^2 := by
  have r : radius (x + shift x a) = radius x := by
    unfold shift
    split <;> simp [radius]
  have t : |(x + shift x a) 0| = |x 0| + a := by
    simp only [shift,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    split
    next h => rw [abs_of_neg h,abs_of_neg (by linarith)];ring
    next h => rw [abs_of_nonneg (not_lt.mp h),abs_of_nonneg (by linarith)]
  rw [← distance,r,← sq_abs ((x + shift x a) 0),t]

theorem shift_into {x : Four} (h : SpinStatistics.interval x ≤ 0) {a : ℝ} (ha : 0 < a) :
    SpinStatistics.interval (x + shift x a) < 0 := by
  rw [shift_eval x ha.le]
  nlinarith [distance x,sq_abs (x 0),abs_nonneg (x 0)]

theorem boundary {x y : Four} (h : 0 < SpinStatistics.interval (y-x)) :
    ∃ z, SpinStatistics.interval (z-x) = 0 ∧ dist z y = gap (y-x) := by
  have p := (gap_bound h).1.le
  refine ⟨y + shift (y-x) (gap (y-x)),?_,?_⟩
  · rw [add_sub_right_comm,shift_eval _ p,gap]
    ring
  · rw [dist_eq_norm,add_sub_cancel_left,shift_norm,abs_of_nonneg p]

theorem flat (g : Scalar) {x y : Four}
    (v : ∀ z, SpinStatistics.interval (z-x) ≤ 0 → g z = 0)
    (h : SpinStatistics.interval (y-x) ≤ 0) : fderiv ℝ g y = 0 := by
  have e (z : Four) (hz : SpinStatistics.interval (z-x) < 0) : fderiv ℝ g z = 0 := by
    have c : Continuous (fun w => SpinStatistics.interval (w-x)) := by
      unfold SpinStatistics.interval
      fun_prop
    have a : (g : Four → ℂ) =ᶠ[𝓝 z] fun _ => 0 :=
      ((c.tendsto z).eventually (gt_mem_nhds hz)).mono fun w hw => v w (le_of_lt hw)
    rw [a.fderiv_eq]
    simp
  have c : Continuous (fun a => y + shift (y-x) a) := by unfold shift;split <;> fun_prop
  have t : Tendsto (fun a => y + shift (y-x) a) (𝓝[>] 0) (𝓝 y) := by
    simpa [shift] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have u : Continuous (fderiv ℝ g) := (g.smooth 1).continuous_fderiv (by simp)
  apply tendsto_nhds_unique ((u.tendsto y).comp t)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (e _ (by rw [add_sub_right_comm];exact shift_into h ha)).symm

def Apart (f g : Scalar) := ∀ x y, f x ≠ 0 → g y ≠ 0 → 0 < SpinStatistics.interval (y-x)

variable {f g : Scalar}

theorem Apart.symm (h : Apart f g) : Apart g f := by
  intro y x hy hx
  rw [← SpinStatistics.interval_neg,neg_sub]
  exact h x y hx hy

theorem Apart.vanish (h : Apart f g) {x : Four} (hx : f x ≠ 0)
    (y : Four) (hy : SpinStatistics.interval (y-x) ≤ 0) : g y = 0 :=
  by_contra fun e => (h x y hx e).not_ge hy

def slope (v : Four) (g : Scalar) : Scalar := lineDerivOpCLM ℂ _ v g

theorem slope_eq (v : Four) (g : Scalar) (x : Four) : slope v g x = fderiv ℝ g x v :=
  SchwartzMap.lineDerivOp_apply_eq_fderiv v g x

theorem Apart.right (h : Apart f g) (v : Four) : Apart f (slope v g) := by
  intro x y hx hy
  by_contra! e
  exact hy (by rw [slope_eq,flat g (h.vanish hx) e];rfl)

theorem Apart.slopes (h : Apart f g) (v w : Four) : Apart (slope v f) (slope w g) :=
  ((h.symm.right v).symm.right w)

end
end Theory.MaxwellReadings.LightKernel
