import math.AdSFocusing

/-!
# Detecting near trapping from the scalar field

The constraint and the two wave equations recover the time derivative of
log A from the scalar alone. Near trapping requires an arbitrarily large
*signed* inward integral on a small sphere. The local comparison with
the initial scalar derivatives also makes the initial metric lower bound
automatic at sufficiently small size.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Filter Topology Real

def inflow (s : Evolution) : Field := fun z => 2 * dt s.phi z * dx s.phi z

def ingress (s : Evolution) (t x : ℝ) :=
  sin x * cos x * ∫ r in (0:ℝ)..t, inflow s (r,x)

variable {s : Evolution} {T t x ε : ℝ} {k : ℕ}

theorem inflow_cont (s : Evolution) : Continuous (inflow s) :=
  (continuous_const.mul (smooth_dt (smooth_phi s)).continuous).mul
    (smooth_dx (smooth_phi s)).continuous

variable (h : s.solves T)
include h

theorem log_rate (u : t ∈ Ioo (0:ℝ) T) (p : x ∈ interiorRadius) :
    HasDerivAt (fun a => -log (s.A (a,x))) (sin x*cos x * inflow s (t,x)) t := by
  have a := pos h (Ioo_subset_Icc_self u) (Ioo_subset_Icc_self p)
  apply ((time_deriv (smooth_A s) t x).log a.ne').neg.congr_deriv
  rw [← neg_div, div_eq_iff a.ne']
  apply mul_left_cancel₀ (coeff p).1.ne'
  have b := rate_eq h u p
  rw [rate,current,Evolution.flux,← factor_simp p] at b
  rw [inflow,dt,dx,(wave h (Ioo_subset_Icc_self u) p).1]
  linear_combination b

theorem log_cont (p : x ∈ interiorRadius) :
    ContinuousOn (fun a => -log (s.A (a,x))) (Icc (0:ℝ) T) := by
  intro t u
  exact ((time_deriv (smooth_A s) t x).log
    (pos h u (Ioo_subset_Icc_self p)).ne').neg.continuousAt.continuousWithinAt

theorem log_drop (t : 0 ≤ T) (p : x ∈ interiorRadius) :
    ingress s T x = log (s.A (0,x)) - log (s.A (T,x)) := by
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t
    (f := fun a => -log (s.A (a,x))) (f' := fun a => sin x*cos x*inflow s (a,x))
    (log_cont h p) (fun _ u => log_rate h u p)
    ((continuous_const.mul ((inflow_cont s).comp
      (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
  rw [ingress,← intervalIntegral.integral_const_mul,d]
  ring

theorem metric_iff (t : 0 ≤ T) (p : x ∈ interiorRadius) (q : 0 < ε) :
    s.A (T,x) < ε ↔ log (s.A (0,x)) - log ε < ingress s T x := by
  rw [log_drop h t p,sub_lt_sub_iff_left,
    log_lt_log_iff (pos h (right_mem_Icc.mpr t) (Ioo_subset_Icc_self p)) q]

theorem mean_inflow (t : 0 < T) (p : x ∈ interiorRadius) :
    ∃ u ∈ Ioo (0:ℝ) T, T * (sin x*cos x) * inflow s (u,x) = ingress s T x := by
  obtain ⟨u,w,b⟩ := exists_hasDerivAt_eq_slope (fun a => -log (s.A (a,x)))
    (fun a => sin x*cos x * inflow s (a,x)) t (log_cont h p) (fun _ r => log_rate h r p)
  rw [sub_zero,eq_div_iff t.ne'] at b
  refine ⟨u,w,?_⟩
  rw [log_drop h t.le p]
  linear_combination b

theorem inflow_bound (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius) :
    |inflow s (t,x)| ≤ s.speed (t,x) * energy s (t,x) := by
  have a := speed_pos h u (Ioo_subset_Icc_self p)
  rw [inflow,dt,dx,(wave h u p).1,show 2*(s.speed (t,x)*s.velocity (t,x))*radial s.phi t x =
      s.speed (t,x)*(2*s.velocity (t,x)*radial s.phi t x) by ring,
    abs_mul,abs_of_pos a]
  apply mul_le_mul_of_nonneg_left _ a.le
  unfold energy dx
  exact abs_le.mpr ⟨by linarith [sq_nonneg (s.velocity (t,x)+radial s.phi t x)],
    by linarith [sq_nonneg (s.velocity (t,x)-radial s.phi t x)]⟩


theorem automatic (t : 0 ≤ T) (a : smallScalar s k ε) (b : 2 ≤ k) (q : 0 ≤ ε)
    (l : ε ≤ 1/30) : s.small k ε := by
  intro x p
  refine ⟨?_,a x p⟩
  rcases p.1.eq_or_lt with r|r
  · subst x
    rw [(h 0 (left_mem_Icc.mpr t)).2.1]
    norm_num
  rcases p.2.eq_or_lt with d|d
  · subst x
    rw [(h 0 (left_mem_Icc.mpr t)).2.2.1]
    norm_num
  have e (y : ℝ) (m : y ∈ Ioo (0:ℝ) x) : energy s (0,y) ≤ 32*ε^2 :=
    (energy_initial h t a b q ⟨m.1,m.2.trans d⟩).trans
      (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (co ⟨m.1,m.2.trans d⟩).le (cos_le_one _)))
  have v := compactness h (left_mem_Icc.mpr t) ⟨r,d⟩ (by positivity : 0 ≤ 32*ε^2) e
  have f := v.trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (sn ⟨r,d⟩).le (sin_le_one _)))
  nlinarith only [f,pow_le_pow_left₀ q l 2]

theorem necessary_inflow (t : 0 < T) (p : x ∈ interiorRadius)
    (a : s.small k ε) (b : 2 ≤ k) (q : 0 < ε) (e : ε ≤ 1/2) (v : s.A (T,x) < ε) :
    log (99/100) - log ε < ingress s T x ∧
      ∃ u ∈ Ioo (0:ℝ) T, 0 < inflow s (u,x) ∧
        log (99/100) - log ε < T * (4*ε) * (s.speed (u,x)*energy s (u,x)) := by
  have r := near_center h (right_mem_Icc.mpr t.le) p a b q (v.trans_le e)
  have d : log (99/100) - log ε < ingress s T x :=
    (sub_le_sub_right
      (log_le_log (by norm_num : (0:ℝ) < 99/100) (a x (Ioo_subset_Icc_self p)).1) _).trans_lt
        ((metric_iff h t.le p q).mp v)
  obtain ⟨u,w,f⟩ := mean_inflow h t p
  have m : 0 < ingress s T x := (sub_pos.mpr (log_lt_log q (by linarith : ε < 99/100))).trans d
  have c := co p
  have z := sn p
  rw [← f] at m
  have g := pos_of_mul_pos_right m (by positivity)
  refine ⟨d,u,w,g,d.trans_le ?_⟩
  rw [← f]
  have y := (mul_le_of_le_one_right z.le (cos_le_one x)).trans ((sin_le p.1.le).trans r.le)
  exact mul_le_mul (mul_le_mul_of_nonneg_left y t.le)
    ((le_abs_self _).trans (inflow_bound h (Ioo_subset_Icc_self w) p)) g.le (by positivity)

omit h in
/-- An exact scalar criterion. The two size and influx parameters are independent.
No condition on the final metric or numerical lower bound on the initial one
appears on the right. The full constraint and wave system is still required. -/
theorem scalar_criterion : UnsolvedTargets.nonlinearAdSConcentration ↔
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, 0 < L → ∃ T : ℝ, 0 < T ∧
      ∃ s : Evolution, s.solves T ∧ smallScalar s k ε ∧
        ∃ x ∈ interiorRadius, L < ingress s T x := by
  constructor
  · intro claim k ε q L _
    let v := min ε (99/100 * exp (-L))
    have l : 0 < v := lt_min q (by positivity)
    obtain ⟨T,t,s,h,a,x,p,w⟩ := claim k v l
    refine ⟨T,t,s,h,fun y hy i hi =>
      ((a y hy).2 i hi).trans (min_le_left _ _),x,p,?_⟩
    have z := log_lt_log (pos h (right_mem_Icc.mpr t.le) (Ioo_subset_Icc_self p))
      (w.trans_le (min_le_right _ _))
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at z
    rw [log_drop h t.le p]
    linarith only [z,log_le_log (by norm_num : (0:ℝ) < 99/100) (a x (Ioo_subset_Icc_self p)).1]
  intro claim k ε q
  obtain ⟨T,t,s,h,a,x,p,w⟩ := claim (max k 2) (min ε (1/30)) (lt_min q (by norm_num))
    (|log ε|+1) (by positivity)
  have v := automatic h t.le a (le_max_right _ _) (le_min q.le (by norm_num)) (min_le_right _ _)
  refine ⟨T,t,s,h,fun y hy => ⟨(v y hy).1,fun i hi =>
    (a y hy i (hi.trans (le_max_left _ _))).trans (min_le_left _ _)⟩,x,p,(metric_iff h t.le p q).mpr ?_⟩
  have z := log_nonpos (pos h (left_mem_Icc.mpr t.le) (Ioo_subset_Icc_self p)).le
    (A_le h (left_mem_Icc.mpr t.le) p)
  linarith only [w,z,neg_le_abs (log ε)]


end
end Theory.AdSConcentration
