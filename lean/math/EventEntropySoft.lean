import math.EventEntropyCycle

/-!
# All finite jumps from a local slope and path consistency

This result is for a continuum interpolation of the ratio. Its
local response is specified to first order only. It uses no
choice of quadratic, polynomial or analytic correction.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

abbrev Ratio := ℝ → ℝ → ℝ

structure SmoothLaw (G : ℝ) (Q : Ratio) : Prop where
  positive : ∀ x > 0, ∀ y > 0, 0 < Q x y
  path : ∀ x > 0, ∀ y > 0, ∀ z > 0, Q x y * Q y z = Q x z
  soft : ∀ x > 0, Tendsto
    (fun h => (Q (x+h) x - 1)/(exp (stationary G x h)-1)) (𝓝[≠] 0) (𝓝 1)

namespace SmoothLaw
variable {G : ℝ} {Q : Ratio} (w : SmoothLaw G Q)
include w

theorem diagonal {x : ℝ} (a : 0 < x) : Q x x = 1 :=
  mul_left_cancel₀ (w.positive x a x a).ne' ((w.path x a x a x a).trans (mul_one _).symm)

theorem slope (g : 0 < G) {x : ℝ} (a : 0 < x) :
    HasDerivAt (fun y => Q y x) (8*π*G*x) x := by
  let b := 8*π*G*x
  have k : 0 < b := by unfold b; positivity
  have t := ((hasDerivAt_id' (0:ℝ)).const_mul b).exp.tendsto_slope_zero
  simp only [zero_add,mul_zero,exp_zero,mul_one,one_mul,smul_eq_mul] at t
  have h := (w.soft x a).mul t
  rw [one_mul] at h
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have ny : y ≠ 0 := hy
  have e : exp (b*y)-1 ≠ 0 := sub_ne_zero.mpr (by
    rw [Ne,exp_eq_one_iff]
    exact mul_ne_zero k.ne' ny)
  change (Q (x+y) x-1)/(exp (b*y)-1)*(y⁻¹*(exp (b*y)-1)) = y⁻¹*(Q (x+y) x-Q x x)
  rw [w.diagonal a,mul_left_comm,div_mul_cancel₀ _ e]

theorem differential (g : 0 < G) {x y : ℝ} (a : 0 < x) (b : 0 < y) :
    HasDerivAt (fun t => log (Q t y)) (8*π*G*x) x := by
  have d := ((w.slope g a).mul_const (Q x y)).log (by
    rw [w.diagonal a,one_mul]; exact (w.positive x a y b).ne')
  apply (d.congr_of_eventuallyEq ?_).congr_deriv
  · rw [w.diagonal a,one_mul,mul_div_cancel_right₀ _ (w.positive x a y b).ne']
  filter_upwards [eventually_gt_nhds a] with t u
  exact congrArg log (w.path t u x a y b).symm

theorem integrate (g : 0 < G) {x y : ℝ} (a : 0 < x) (b : 0 < y) :
    log (Q x y) = 4*π*G*(x^2-y^2) := by
  have d (u : ℝ) (p : u ∈ Ioi (0:ℝ)) := w.differential g p b
  have k (u : ℝ) : HasDerivAt (fun t => 4*π*G*(t^2-y^2)) (8*π*G*u) u := by
    apply ((((hasDerivAt_id' u).pow 2).sub_const (y^2)).const_mul _).congr_deriv
    ring
  exact isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi (0:ℝ)).isPreconnected
    (fun u p => (d u p).differentiableAt.differentiableWithinAt)
    (fun u _ => (k u).differentiableAt.differentiableWithinAt)
    (fun u p => (d u p).deriv.trans (k u).deriv.symm) (show y ∈ Ioi (0:ℝ) from b)
    (by rw [w.diagonal b,log_one,sub_self,mul_zero]) (show x ∈ Ioi (0:ℝ) from a)

theorem unique (g : 0 < G) {x y : ℝ} (a : 0 < x) (b : 0 < y) :
    Q x y = exp ((surface G x-surface G y)/(4*G)) := by
  apply Real.log_injOn_pos (w.positive x a y b) (exp_pos _)
  rw [w.integrate g a b,log_exp]
  unfold surface
  field_simp
  ring

end SmoothLaw

end
end Theory.EventGeometry.Entropy
