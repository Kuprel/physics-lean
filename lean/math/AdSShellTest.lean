import math.AdSScale

/-!
# A purely spatial test for U32

The energy in a short interval ending at x, multiplied by x, is a
dimensionless matter diagnostic. Requiring large readings at arbitrarily
small radii and arbitrarily small relative widths is equivalent to U32.
The equations still have to be solved for the entire time interval.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Filter Topology Real

def reading (s : Evolution) (t θ x : ℝ) :=
  x * ∫ y in innerRadius θ x..x, energy s (t,y)

variable {s : Evolution} {t x θ T : ℝ}

theorem continuous_energy (s : Evolution) : Continuous (energy s) :=
  ((smooth_dx (smooth_phi s)).continuous.pow 2).add ((smooth_velocity s).continuous.pow 2)

variable (h : s.solves T) (u : t ∈ Icc (0:ℝ) T)
include h u

theorem energy_drop (p : x ∈ interiorRadius) (l : x ≤ 1) (a : 0 < θ) (b : θ ≤ 1/2) :
    reading s t θ x / 8 ≤ drop s t (innerRadius θ x) x ∧
      drop s t (innerRadius θ x) x ≤ reading s t θ x := by
  obtain ⟨q,k,w⟩ := shell p a b
  let f (y : ℝ) := energy s (t,y)
  have c : Continuous f := (continuous_energy s).comp (continuous_const.prodMk continuous_id)
  have j : Continuous (fun y => sin y * cos y * f y) := by fun_prop
  have g : drop s t (innerRadius θ x) x =
      ∫ y in innerRadius θ x..x, sin y * cos y * f y := by
    have v := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le k.le
      (f := fun y => -s.δ (t,y)) (f' := fun y => sin y * cos y * f y)
      (fun y _ => (space_deriv (smooth_δ s) t y).neg.continuousAt.continuousWithinAt)
      (fun y hy => by
        apply (space_deriv (smooth_δ s) t y).neg.congr_deriv
        rw [(constraints h u (between q p (Ioo_subset_Icc_self hy))).2,neg_mul,neg_mul,neg_neg]) (j.intervalIntegrable _ _)
    rw [drop,v]
    ring
  rw [g,reading,mul_div_right_comm,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have z (y : ℝ) (hy : y ∈ Icc (innerRadius θ x) x) :
      x/8 ≤ sin y*cos y ∧ sin y*cos y ≤ x := by
    have e := between q p hy
    obtain ⟨m,n⟩ := trig e (hy.2.trans l)
    refine ⟨?_,(mul_le_of_le_one_right (sn e).le (cos_le_one _)).trans ((sin_le e.1.le).trans hy.2)⟩
    have r := mul_le_mul n m (by norm_num) (sn e).le
    linarith only [r,w,hy.1]
  have nonneg (y : ℝ) : 0 ≤ f y := by unfold f energy; positivity
  constructor
  · exact intervalIntegral.integral_mono_on k.le
      ((continuous_const.mul c).intervalIntegrable _ _) (j.intervalIntegrable _ _)
      (fun y hy => mul_le_mul_of_nonneg_right (z y hy).1 (nonneg y))
  exact intervalIntegral.integral_mono_on k.le (j.intervalIntegrable _ _)
    ((continuous_const.mul c).intervalIntegrable _ _)
    (fun y hy => mul_le_mul_of_nonneg_right (z y hy).2 (nonneg y))

theorem detector (p : x ∈ interiorRadius) (l : x ≤ 1) (a : 0 < θ) (b : θ ≤ 1/2) :
    θ/32 * exp (-reading s t θ x) ≤ s.A (t,x) ∧
      s.A (t,x) ≤ exp (-(reading s t θ x / 8)) + 128*θ := by
  obtain ⟨q,k,_⟩ := shell p a b
  obtain ⟨e,f⟩ := width p l a b
  obtain ⟨r,v⟩ := edge h u q p k (by positivity : 0 ≤ θ/32) e f
  obtain ⟨g,j⟩ := energy_drop h u p l a b
  exact ⟨(mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg j)) (by positivity)).trans r,
    v.trans (add_le_add_left (exp_le_exp.mpr (neg_le_neg g)) _)⟩

omit h u in
theorem shell_criterion : UnsolvedTargets.nonlinearAdSConcentration ↔
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ θ ∈ Ioc (0:ℝ) (1/2), ∀ L : ℝ, 0 < L →
      ∃ T : ℝ, 0 < T ∧ ∃ s : Evolution, s.solves T ∧ smallScalar s k ε ∧
        ∃ x ∈ interiorRadius, x < ε ∧ L < reading s T θ x := by
  constructor
  · intro claim k ε e θ a L _
    let v := min (min (ε/4) (1/4)) (θ/32 * exp (-L))
    have j := a.1
    have g : 0 < v := by unfold v; positivity
    obtain ⟨T,t,s,h,b,x,p,w⟩ := claim (max k 2) v g
    have r : v ≤ ε/4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have o : v ≤ 1/4 := le_trans (min_le_left _ _) (min_le_right _ _)
    have z := near_center h (right_mem_Icc.mpr t.le) p b (le_max_right _ _) g
      (w.trans_le (by linarith only [o]))
    refine ⟨T,t,s,h,fun y hy i hi => ((b y hy).2 i (hi.trans (le_max_left _ _))).trans
      (by linarith only [r,e]),x,p,by linarith only [r,z],?_⟩
    have m := (detector h (right_mem_Icc.mpr t.le) p (by linarith only [o,z]) a.1 a.2).1
    have q := m.trans_lt (w.trans_le (min_le_right _ _))
    exact neg_lt_neg_iff.mp (exp_lt_exp.mp (lt_of_mul_lt_mul_left q (by positivity)))
  intro claim k ε e
  let θ := min (ε/256) (1/2)
  have a : θ ∈ Ioc (0:ℝ) (1/2) := ⟨by unfold θ; positivity,min_le_right _ _⟩
  have z : 128*θ ≤ ε/2 := by linarith only [show θ ≤ ε/256 from min_le_left _ _]
  obtain ⟨T,t,s,h,b,x,p,r,w⟩ := claim (max k 2) (min ε (1/30)) (by positivity) θ a
    (8*(|log (ε/2)|+1)) (by positivity)
  have v := automatic h t.le b (le_max_right _ _) (by positivity) (min_le_right _ _)
  refine ⟨T,t,s,h,fun y hy => ⟨(v y hy).1,fun i hi =>
    (b y hy i (hi.trans (le_max_left _ _))).trans (min_le_left _ _)⟩,x,p,?_⟩
  have l : x ≤ 1 := r.le.trans ((min_le_right _ _).trans (by norm_num))
  have q : exp (-(reading s T θ x / 8)) < ε/2 := by
    rw [← lt_log_iff_exp_lt (half_pos e)]
    linarith only [w,neg_le_abs (log (ε/2))]
  exact (detector h (right_mem_Icc.mpr t.le) p l a.1 a.2).2.trans_lt
    (by linarith only [z,q])

end
end Theory.AdSConcentration
