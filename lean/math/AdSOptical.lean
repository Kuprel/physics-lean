import math.AdSContrastTest

/-!
# Mean inverse wave speed on adjacent shells

This optical length per unit coordinate width uses a single frozen
metric slice. No approximation to a time-dependent null trajectory
is assumed.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real MeasureTheory

def delay (s : Evolution) (t x : ℝ) := (∫ y in x..2*x, (s.speed (t,y))⁻¹) / x

variable {s : Evolution} {t T x R : ℝ}
  (h : s.solves T) (u : t ∈ Icc (0:ℝ) T)
include h u

theorem delay_range (l : 0 < x) (m : 2*x ≤ 1) :
    (s.speed (t,2*x))⁻¹ ≤ delay s t x ∧ delay s t x ≤ (s.speed (t,x))⁻¹ := by
  have p := small_radius l (by linarith only [m])
  have q : 2*x ∈ interiorRadius := small_radius (by positivity) m
  have k : x ≤ 2*x := by linarith only [l]
  have c : ContinuousOn (fun y => (s.speed (t,y))⁻¹) (Icc x (2*x)) := by
    apply ContinuousOn.inv₀
    · exact ((smooth_speed s).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact fun _ e => (one_pos.trans_le (speed_ge h u (between p q e))).ne'
  have i := c.intervalIntegrable_of_Icc (μ := volume) k
  have a := intervalIntegral.integral_mono_on k
    (intervalIntegrable_const (c := (s.speed (t,2*x))⁻¹)) i
    (fun y e => by
      simpa only [one_div] using one_div_le_one_div_of_le
        (one_pos.trans_le (speed_ge h u (between p q e)))
        (speed_mono h u (Ioo_subset_Ico_self (between p q e)) (Ioo_subset_Ico_self q) e.2))
  have b := intervalIntegral.integral_mono_on k i
    (intervalIntegrable_const (c := (s.speed (t,x))⁻¹))
    (fun y e => by
      simpa only [one_div] using one_div_le_one_div_of_le (one_pos.trans_le (speed_ge h u p))
        (speed_mono h u (Ioo_subset_Ico_self p) (Ioo_subset_Ico_self (between p q e)) e.1))
  rw [intervalIntegral.integral_const,smul_eq_mul,show 2*x-x=x by ring,mul_comm x] at a b
  exact ⟨(le_div_iff₀ l).mpr a,(div_le_iff₀ l).mpr b⟩

theorem adjacent (l : 0 < x) (m : 4*x ≤ 1) (v : 0 < R)
    (a : R^2 * s.speed (t,x) < s.speed (t,2*x)) :
    ∃ y : ℝ, 0 < y ∧ y ≤ x ∧ R * delay s t (2*y) < delay s t y := by
  by_cases b : R * delay s t (2*x) < delay s t x
  · exact ⟨x,l,le_rfl,b⟩
  refine ⟨x/2,half_pos l,by linarith only [l],?_⟩
  have p := one_pos.trans_le (speed_ge h u (small_radius l (by linarith only [m])))
  have q := one_pos.trans_le (speed_ge h u
    (small_radius (show 0 < 2*x by positivity) (by linarith only [m])))
  have j := (delay_range h u (half_pos l) (by linarith only [m])).1
  rw [show 2*(x/2) = x by ring] at j ⊢
  refine lt_of_lt_of_le ?_ j
  have f := (delay_range h u (show 0 < 2*x by positivity) (by linarith only [m])).2
  have d := (not_lt.mp b).trans (mul_le_mul_of_nonneg_left f v.le)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left d v.le)
  rw [← mul_assoc,← sq]
  field_simp
  exact a

theorem delay_contrast (l : 0 < x) (m : 4*x ≤ 1) (v : 0 < R)
    (a : R * delay s t (2*x) < delay s t x) :
    R * s.speed (t,x) < s.speed (t,4*x) := by
  have p := one_pos.trans_le (speed_ge h u (small_radius l (by linarith only [m])))
  have q := one_pos.trans_le (speed_ge h u (small_radius (show 0 < 4*x by positivity) m))
  have j := (delay_range h u l (by linarith only [m])).2
  have f := (delay_range h u (show 0 < 2*x by positivity) (by linarith only [m])).1
  rw [show 2*(2*x) = 4*x by ring] at f
  have z := (mul_le_mul_of_nonneg_left f v.le).trans_lt (a.trans_le j)
  field_simp at z
  exact z

omit h u in
theorem delay_criterion : UnsolvedTargets.nonlinearAdSConcentration ↔
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
      ∃ T : ℝ, 0 < T ∧ ∃ s : Evolution, s.solves T ∧ smallScalar s k ε ∧
        ∃ x : ℝ, 0 < x ∧ x < ε ∧ 4*x ≤ 1 ∧ R*delay s T (2*x) < delay s T x := by
  constructor
  · intro claim k ε e R r
    obtain ⟨T,t,s,h,b,x,l,j,m,a⟩ := speed_criterion.mp claim k ε e (R^2) (by positivity)
    obtain ⟨y,p,q,v⟩ := adjacent h (right_mem_Icc.mpr t.le) l m r a
    exact ⟨T,t,s,h,b,y,p,q.trans_lt j,by linarith only [q,m],v⟩
  intro claim k ε e
  obtain ⟨T,t,s,h,b,x,l,_,m,a⟩ := claim (max k 2) (min ε (1/30)) (by positivity)
    (exp (log (16*4^2)/ε)) (exp_pos _)
  have u := automatic h t.le b (le_max_right _ _) (by positivity) (min_le_right _ _)
  have p := small_radius l (by linarith only [m])
  have q := small_radius (show 0 < 4*x by positivity) m
  have g := delay_contrast h (right_mem_Icc.mpr t.le) l m (exp_pos _) a
  obtain ⟨y,j,v⟩ := speed_witness h (right_mem_Icc.mpr t.le) p q (L := 4)
    (by linarith only [l]) m le_rfl e g
  exact ⟨T,t,s,h,fun z hz => ⟨(u z hz).1,fun i hi =>
    (b z hz i (hi.trans (le_max_left _ _))).trans (min_le_left _ _)⟩,
    y,between p q (Ioo_subset_Icc_self j),v⟩

end
end Theory.AdSConcentration
