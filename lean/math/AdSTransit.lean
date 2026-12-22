import math.AdSInfall

/-!
# A logarithmic lower bound on inward transit time

One fixed observer at 4x times the crossing of the annulus [x,2x].
For a path ending at (T,x) with c = A(T,x), the elapsed proper time
is at least (3x/16) log((c+4)/c). The metric can evolve throughout.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Real Set

variable {s : Evolution} {a T t x R : ℝ} {r : ℝ → ℝ}
  (h : s.solves T) (l : 0 < x) (b : 4*x ≤ 1) (c : Crossing s a T x r)
include h l b c

theorem transit_mono :
    MonotoneOn (fun t => 16*observerTime s (4*x) t + 3*x*log (allowance s T x r t))
      (Icc a T) := by
  have d (t) (z : t ∈ Icc a T) :
      HasDerivAt (fun u => 16*observerTime s (4*x) u + 3*x*log (allowance s T x r u))
        (16*lapseAt s (4*x) t + 3*x*((4*(-s.speed (t,r t))/x)/allowance s T x r t)) t :=
    ((observer_rate s (4*x) t).const_mul 16).add (((allowance_rate c z).log
      (allowance_pos h l b c z).ne').const_mul _)
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun t => 16*lapseAt s (4*x) t + 3*x*((4*(-s.speed (t,r t))/x)/allowance s T x r t))
    (convex_Icc _ _) (fun _ z => (d _ z).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Icc]
    exact fun _ z => (d _ (Ioo_subset_Icc_self z)).hasDerivWithinAt
  rw [interior_Icc]
  intro t z
  have p := Ioo_subset_Icc_self z
  have e := allowance_pos h l b c p
  rw [show 3*x*((4*(-s.speed (t,r t))/x)/allowance s T x r t) =
      -(12*s.speed (t,r t))/allowance s T x r t by field_simp; ring]
  rw [neg_div,← sub_eq_add_neg,sub_nonneg,div_le_iff₀ e]
  linarith only [infall_speed h l b c p]

theorem transit_delay :
    3*x * log ((s.A (T,x)+4)/s.A (T,x)) ≤
      16 * (observerTime s (4*x) T - observerTime s (4*x) a) := by
  have g := transit_mono h l b c (left_mem_Icc.mpr c.start_time.2.le)
    (right_mem_Icc.mpr c.start_time.2.le) c.start_time.2.le
  have p := small_radius l (by linarith only [b] : x ≤ 1)
  have q := pos h (right_mem_Icc.mpr (c.start_time.1.trans c.start_time.2).le)
    (Ioo_subset_Icc_self p)
  have w : 4*(2*x-x)/x = 4 := by field_simp; ring
  simp only [allowance,c.start,c.finish,w,sub_self,mul_zero,zero_div,add_zero] at g
  rw [log_div (by positivity) q.ne']
  linarith only [g]

theorem long_crossing (v : s.A (T,x) < exp (-(16*R/3))) :
    R*x < observerTime s (4*x) T - observerTime s (4*x) a := by
  have q := pos h (right_mem_Icc.mpr (c.start_time.1.trans c.start_time.2).le)
    (Ioo_subset_Icc_self (small_radius l (by linarith only [b])))
  have p : 16*R/3 < log ((s.A (T,x)+4)/s.A (T,x)) := by
    rw [lt_log_iff_exp_lt (by positivity),lt_div_iff₀ q]
    have z := mul_lt_mul_of_pos_left v (exp_pos (16*R/3))
    rw [← exp_add,add_neg_cancel,exp_zero] at z
    linarith only [z,q]
  linarith only [mul_lt_mul_of_pos_left p l,transit_delay h l b c]

end
end Theory.AdSConcentration
