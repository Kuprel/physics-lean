import math.AdSDelayEstimate

/-!
# A persistent annulus in the evolving metric

If A(t,x) is below η exp(−8R)/4, an entire fixed annulus to
the outside of x stays below η for boundary clock distances up
to 2Rx. This concerns a time interval of the actual solution, in
both time directions up to its endpoints.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

def band (x η : ℝ) := Icc (x + η*x/16) (x + η*x/8)

variable {s : Evolution} {T t u x y R η : ℝ}

theorem band_left (l : 0 < x) (b : 0 < η) : x + η*x/16 ∈ band x η :=
  left_mem_Icc.mpr (by linarith only [mul_pos b l])

theorem band_radius (l : 0 < x) (b : 0 < η) (m : η ≤ 1) (p : y ∈ band x η) :
    x < y ∧ y ≤ 2*x := by
  exact ⟨by linarith only [p.1,mul_pos b l],
    by linarith only [p.2,mul_le_mul_of_nonneg_right m l.le,l]⟩

theorem band_space (l : 0 < x) (r : 4*x ≤ 1) (b : 0 < η) (m : η ≤ 1)
    (p : y ∈ band x η) : y ∈ interiorRadius ∧ y ≤ 1/2 := by
  obtain ⟨j,k⟩ := band_radius l b m p
  exact ⟨small_radius (l.trans j) (by linarith only [k,r]),by linarith only [k,r]⟩

theorem band_cost (l : 0 < x) {c : ℝ} (v : 0 < c) (d : c < η/4 * exp (-(8*R))) :
    delayRadius x c 4 (2*R*x) ≤ x + η*x/16 := by
  have j := mul_lt_mul_of_pos_right d (exp_pos (8*R))
  rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one] at j
  have w : c * exp (4*(2*R*x)/x) ≤ η/4 := by
    rw [show 4*(2*R*x)/x = 8*R by field_simp; ring]
    exact j.le
  exact (delay_room l v.le (by norm_num) w).trans_eq (by ring)

variable (h : s.solves T) (p : t ∈ Icc (0:ℝ) T) (l : 0 < x) (r : 4*x ≤ 1)
  (b : 0 < η) (m : η ≤ 1) (q : 0 < R) (d : s.A (t,x) < η/4 * exp (-(8*R)))
include h p l r b m q d

theorem persistent_band (w : u ∈ Icc (0:ℝ) T)
    (z : |boundaryTime s u-boundaryTime s t| ≤ 2*R*x) (j : y ∈ band x η) :
    s.A (u,y) < η := by
  have f := small_radius l (by linarith only [r] : x ≤ 1)
  obtain ⟨v,a⟩ := band_space l r b m j
  have g := band_cost l (pos h p (Ioo_subset_Icc_self f)) d
  have e := delay_bound h p f v (by norm_num) (cap_four v.1 a) (g.trans j.1) w z
  have i := (exp_le_one_iff.mpr (by linarith only [q] : -(8*R) ≤ 0))
  have c := d.trans_le (mul_le_of_le_one_right (by positivity) i)
  have y₀ : 4*(y-x)/x ≤ η/2 := (div_le_iff₀ l).mpr (by linarith only [j.2])
  linarith only [b,c,e,y₀]

theorem band_duration {k : ℕ} {ε : ℝ} (a : s.small k ε) (v : η ≤ 1/2) :
    2*R*x < boundaryTime s t := by
  by_contra! g
  have z : |boundaryTime s 0-boundaryTime s t| ≤ 2*R*x := by
    rw [time_zero,zero_sub,abs_neg,abs_of_nonneg (p.1.trans (clock_ge h p))]
    exact g
  have y := band_left l b
  have w := persistent_band h p l r b m q d (left_mem_Icc.mpr (p.1.trans p.2)) z y
  have c := (a _ (Ioo_subset_Icc_self (band_space l r b m y).1)).1
  linarith only [v,w,c]

theorem final_band {k : ℕ} {ε : ℝ} (a : s.small k ε) (v : η ≤ 1/2) :
    ∃ t₀ ∈ Ioo (0:ℝ) t, boundaryTime s t - boundaryTime s t₀ = 2*R*x ∧
      ∀ z ∈ Icc t₀ t, ∀ y ∈ band x η, s.A (z,y) < η := by
  have e := band_duration h p l r b m q d a v
  have j : 0 < 2*R*x := by positivity
  have c : Continuous (boundaryTime s) :=
    continuous_iff_continuousAt.mpr fun z => (clock_rate s z).continuousAt
  obtain ⟨t₀,w,u⟩ := intermediate_value_Icc p.1 c.continuousOn
    (show boundaryTime s t - 2*R*x ∈ Icc (boundaryTime s 0) (boundaryTime s t) by
      rw [time_zero]; exact ⟨by linarith only [e],by linarith only [j]⟩)
  have s₀ : 0 < t₀ := w.1.lt_of_ne fun g => by rw [← g,time_zero] at u; linarith only [e,u]
  have s₁ : t₀ < t := w.2.lt_of_ne fun g => by rw [g] at u; linarith only [u,j]
  refine ⟨t₀,⟨s₀,s₁⟩,by linarith only [u],fun z g y y₀ => ?_⟩
  have z₀ := Icc_subset_Icc s₀.le p.2 g
  apply persistent_band h p l r b m q d z₀ _ y₀
  have y₁ := clock_mono h (Icc_subset_Icc le_rfl p.2 w) z₀ g.1
  have y₂ := clock_mono h z₀ p g.2
  exact abs_le.mpr ⟨by linarith only [u,y₁],by linarith only [y₂,j]⟩

end
end Theory.AdSConcentration
