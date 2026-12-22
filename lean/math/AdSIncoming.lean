import math.AdSLightPath

/-!
# A near-trapping event has an incoming light crossing

The initial mass at radius 2x is too small to account for the mass
at (T,x). The past extension of the inward null ray must therefore
hit 2x strictly after time zero.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Real Set

structure Crossing (s : Evolution) (a T x : ℝ) (r : ℝ → ℝ) : Prop where
  start_time : a ∈ Ioo (0:ℝ) T
  start : r a = 2*x
  finish : r T = x
  annulus : ∀ t ∈ Icc a T, r t ∈ Icc x (2*x)
  inward : ∀ t ∈ Icc a T, HasDerivAt r (-s.speed (t,r t)) t

variable {s : Evolution} {a T t x y ε : ℝ} {r : ℝ → ℝ} {k : ℕ}

theorem inner_space (l : 0 < x) (w : 2*x ≤ 1) (p : y ∈ Icc x (2*x)) :
    y ∈ interiorRadius := small_radius (l.trans_le p.1) (p.2.trans w)

theorem initial_shortfall (u : s.small k ε) (l : 0 < x) (w : 2*x ≤ 1)
    (b : s.A (T,x) < 1/4) : mass s 0 (2*x) < mass s T x := by
  have p := small_radius (show 0 < 2*x by positivity) w
  have q := small_radius l (by linarith only [w] : x ≤ 1)
  have z := (u _ (Ioo_subset_Icc_self p)).1
  have e := mul_le_mul_of_nonneg_left (show 1-s.A (0,2*x) ≤ 1/100 by
    linarith only [z]) (coeff p).1.le
  have f := mul_lt_mul_of_pos_left (show 3/4 < 1-s.A (T,x) by
    linarith only [b]) (coeff q).1
  unfold mass
  linarith only [e,f,factor_upper p w,factor_ge q,sq_nonneg x]

variable (h : s.solves T)
include h

theorem incoming_anti (l : 0 < x) (w : 2*x ≤ 1)
    (d : ∀ t ∈ Icc (0:ℝ) T, HasDerivAt r (incoming s x t (r t)) t) :
    AntitoneOn r (Icc (0:ℝ) T) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => incoming s x t (r t))
    (convex_Icc _ _) (fun _ g => (d _ g).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Icc]
    exact fun _ g => (d _ (Ioo_subset_Icc_self g)).hasDerivWithinAt
  rw [interior_Icc]
  intro t g
  exact neg_nonpos.mpr (speed_pos h (Ioo_subset_Icc_self g)
    (Ioo_subset_Icc_self (inner_space l w (clamp_range l (r t))))).le

theorem incoming_crossing (v : 0 < T) (u : s.small k ε) (l : 0 < x)
    (w : 2*x ≤ 1) (b : s.A (T,x) < 1/4) :
    ∃ a r, Crossing s a T x r := by
  obtain ⟨r,j,d⟩ := incoming_path s l v.le
  have g := incoming_anti h l w d
  have p := left_mem_Icc.mpr v.le
  have q := right_mem_Icc.mpr v.le
  have lo (t) (e : t ∈ Icc 0 T) : x ≤ r t := j ▸ g e q e.2
  have dr (t) (e : t ∈ Icc 0 T) (z : r t ≤ 2*x) :
      HasDerivAt r (-s.speed (t,r t)) t := by
    have m := d t e
    rwa [incoming,clamp_eq ⟨lo t e,z⟩] at m
  have y : 2*x < r 0 := by
    by_contra! k₀
    have hi (t) (e : t ∈ Icc 0 T) := (g p e e.1).trans k₀
    have m (t) (e : t ∈ Icc 0 T) := inner_space l w ⟨lo t e,hi t e⟩
    have o := inward_order h le_rfl le_rfl m (fun t e => dr t e (hi t e)) (fun _ _ => le_rfl)
    have a₀ := mass_mono h p (Ioo_subset_Ico_self (m _ p))
      (Ioo_subset_Ico_self (small_radius (by positivity) w)) k₀
    have c := (o p q v.le).trans a₀
    simp only [j] at c
    exact (initial_shortfall u l w b).not_ge c
  have cr : ContinuousOn r (Icc 0 T) := fun t e => (d t e).continuousAt.continuousWithinAt
  obtain ⟨a,m,e⟩ := intermediate_value_Icc' v.le cr
    (show 2*x ∈ Icc (r T) (r 0) from ⟨by linarith only [j,l],y.le⟩)
  have m₀ : 0 < a := m.1.lt_of_ne fun z => by rw [← z] at e; linarith only [y,e]
  have m₁ : a < T := m.2.lt_of_ne fun z => by rw [z] at e; linarith only [j,l,e]
  have f : Icc a T ⊆ Icc 0 T := Icc_subset_Icc m₀.le le_rfl
  have h₀ (t) (i : t ∈ Icc a T) := (g m (f i) i.1).trans e.le
  exact ⟨a,r,⟨m₀,m₁⟩,e,j,fun t i => ⟨lo t (f i),h₀ t i⟩,fun t i => dr t (f i) (h₀ t i)⟩

theorem path_mass (l : 0 < x) (w : 2*x ≤ 1) (c : Crossing s a T x r) (z : t ∈ Icc a T) :
    mass s T x ≤ mass s t (r t) := by
  have j := inward_order h c.start_time.1.le le_rfl
    (fun y e => inner_space l w (c.annulus y e)) c.inward (fun _ _ => le_rfl)
  have k := j z (right_mem_Icc.mpr c.start_time.2.le) z.2
  simpa only [c.finish] using k

end
end Theory.AdSConcentration
