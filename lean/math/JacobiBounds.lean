import math.HolographyBenchmarks

/-!
# Uniform short-time control of scalar Jacobi channels

Use the mean value theorem twice and a maximum on the whole launch
interval. The estimates require only the supplied differential
equations, the magnitude bound and the variation bound on the channel.
-/
namespace Theory.JacobiBounds
noncomputable section
set_option autoImplicit false
open Set UnsolvedTargets.MovingProbe

variable {f v : ℝ → ℝ} {x t M h : ℝ}

theorem increment (ht : x ≤ t) (d : ∀ s ∈ Icc x t, HasDerivAt f (v s) s)
    (b : ∀ s ∈ Icc x t, |v s| ≤ M) : |f t-f x| ≤ M*(t-x) := by
  rcases ht.eq_or_lt with rfl|l
  · simp
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope f v l
    (fun s a => (d s a).continuousAt.continuousWithinAt)
    (fun s a => d s (Ioo_subset_Icc_self a))
  have k := b s (Ioo_subset_Icc_self hs)
  rw [e,abs_div,abs_of_pos (sub_pos.mpr l),div_le_iff₀ (sub_pos.mpr l)] at k
  exact k

theorem linear_error (ht : 0 ≤ t) (hm : 0 ≤ M)
    (d : ∀ s ∈ Icc 0 t, HasDerivAt f (v s) s)
    (b : ∀ s ∈ Icc 0 t, ∃ a, HasDerivAt v a s ∧ |a| ≤ M) :
    |f t-f 0-t*v 0| ≤ M*t^2 := by
  have r (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt v (deriv v s) s := by
    obtain ⟨a,j,_⟩ := b s hs
    rw [j.deriv]
    exact j
  have w (s : ℝ) (hs : s ∈ Icc 0 t) : |deriv v s| ≤ M := by
    obtain ⟨a,j,l⟩ := b s hs
    rwa [j.deriv]
  have q (s : ℝ) (hs : s ∈ Icc 0 t) : |v s-v 0| ≤ M*t := by
    have sub := Icc_subset_Icc_right (b := (0:ℝ)) hs.2
    have e := increment hs.1 (fun y hy => r y (sub hy)) (fun y hy => w y (sub hy))
    rw [sub_zero] at e
    exact e.trans (mul_le_mul_of_nonneg_left hs.2 hm)
  have u (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun y => f y-y*v 0) (v s-v 0) s := by
    simpa only [one_mul] using (d s hs).fun_sub ((hasDerivAt_id' s).mul_const (v 0))
  have e := increment ht u q
  simp only [zero_mul,sub_zero,mul_assoc,← sq] at e
  rw [sub_right_comm]
  exact e

theorem envelope (hh : 0 < h) (hi : h ≤ 1/1000) (hf : |f 0| ≤ 1) (hv : |v 0| ≤ 1)
    (d : ∀ s ∈ Icc 0 (2*h), HasDerivAt f (v s) s)
    (b : ∀ s ∈ Icc 0 (2*h), ∃ a, HasDerivAt v a s ∧ |a| ≤ |f s|)
    (t : ℝ) (ht : t ∈ Icc 0 (2*h)) : |f t| ≤ 2 := by
  have c : ContinuousOn (fun s => |f s|) (Icc 0 (2*h)) :=
    fun s a => (d s a).continuousAt.abs.continuousWithinAt
  obtain ⟨x,hx,z⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by positivity)) c
  have sub := Icc_subset_Icc_right (b := (0:ℝ)) hx.2
  have w := linear_error hx.1 (abs_nonneg (f x)) (fun s a => d s (sub a))
    (fun s a => by
      obtain ⟨k,e,r⟩ := b s (sub a)
      exact ⟨k,e,r.trans (z (sub a))⟩)
  have u : |x*v 0| ≤ x := by
    rw [abs_mul,abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right hx.1 hv
  have e : |f x| ≤ |f x| * x^2+x+1 := by
    have p := (abs_add_le (f x-f 0-x*v 0) (x*v 0)).trans (add_le_add w u)
    rw [sub_add_cancel] at p
    simpa only [sub_add_cancel] using (abs_add_le (f x-f 0) (f 0)).trans (add_le_add p hf)
  have l : x ≤ 1/4 := by linarith [hx.2]
  have r : x^2 ≤ 1/4 := by nlinarith [hx.1]
  exact (z ht).trans (show |f x| ≤ 2 by linarith [mul_le_mul_of_nonneg_left r (abs_nonneg (f x))])

variable (a : Run h)

theorem accel (hs : x ∈ Icc 0 (2*h)) (y : ℝ) : |-(a.K x)*y| ≤ |y| := by
  rw [abs_mul,abs_neg]
  exact mul_le_of_le_one_left (abs_nonneg _) (a.bounded x hs)

theorem bounded_A (hh : 0 < h) (hi : h ≤ 1/1000) (s : ℝ) (hs : s ∈ Icc 0 (2*h)) :
    |a.A s| ≤ 2 := by
  exact envelope hh hi (by simp [a.start.1]) (by simp [a.start.2.2.1])
    (fun t ht => (a.motion t ht).1) (fun t ht =>
      ⟨_,(a.motion t ht).2.2.1,accel a ht _⟩) s hs

theorem bounded_B (hh : 0 < h) (hi : h ≤ 1/1000) (s : ℝ) (hs : s ∈ Icc 0 (2*h)) :
    |a.B s| ≤ 2 := by
  exact envelope hh hi (by simp [a.start.2.1]) (by simp [a.start.2.2.2])
    (fun t ht => (a.motion t ht).2.1) (fun t ht =>
      ⟨_,(a.motion t ht).2.2.2,accel a ht _⟩) s hs

theorem first_A (hh : 0 < h) (hi : h ≤ 1/1000) (ht : t ∈ Icc 0 (2*h)) :
    |a.A t-1| ≤ 2*t^2 := by
  have s := Icc_subset_Icc_right (b := (0:ℝ)) ht.2
  have e := linear_error ht.1 (show (0:ℝ) ≤ 2 by norm_num)
    (fun x hx => (a.motion x (s hx)).1) (fun x hx =>
      ⟨_,(a.motion x (s hx)).2.2.1,(accel a (s hx) _).trans (bounded_A a hh hi x (s hx))⟩)
  simpa [a.start.1,a.start.2.2.1] using e

theorem first_B (hh : 0 < h) (hi : h ≤ 1/1000) (ht : t ∈ Icc 0 (2*h)) :
    |a.B t| ≤ 2*t := by
  have s := Icc_subset_Icc_right (b := (0:ℝ)) ht.2
  have e := linear_error ht.1 (show (0:ℝ) ≤ 2 by norm_num)
    (fun x hx => (a.motion x (s hx)).2.1) (fun x hx =>
      ⟨_,(a.motion x (s hx)).2.2.2,(accel a (s hx) _).trans (bounded_B a hh hi x (s hx))⟩)
  rw [a.start.2.1,a.start.2.2.2,sub_zero,mul_one] at e
  rw [abs_le] at e ⊢
  have r : t ≤ 1/2 := by linarith [ht.2]
  constructor <;> nlinarith [ht.1]

end
end Theory.JacobiBounds
