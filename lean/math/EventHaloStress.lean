import math.EventHaloProfile

/-!
# Stress, regularity and mass of the example

The radial pressure is negative. The transverse pressure is
positive. Both are smaller in magnitude than the density at
every exterior radius.
-/
namespace Theory.EventGeometry.Spherical.Radial.Halo
noncomputable section
open Real Set

variable {r : ℝ}

theorem compare (v : 5 < r) :
    0 < e r ∧ e r < c r ∧ c r < b r ∧ (r ≤ 10 → e r < b r - c r) := by
  have p : 0 < r := by linarith only [v]
  have a := pow_lt_pow_left₀ (show r+4 < 2*r by linarith) (by positivity) (show 3 ≠ 0 by decide)
  have w : b r-c r = 144/(r+4)^3 := by rw [b,c]; field_simp; ring
  refine ⟨by unfold e; positivity,?_,?_,?_⟩
  · rw [e,c,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [a,pow_pos p 3]
  · rw [← sub_pos,w]; positivity
  intro h
  rw [w,e,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [a,mul_le_mul_of_nonneg_right h (sq_nonneg r),sq_pos_of_pos p]

theorem horizon (v : √model.h < r) : 5 < r := by norm_num [model] at v ⊢; exact v

theorem strict (v : 5 < r) :
    factor.pressure r < 0 ∧ 0 < factor.transverse r ∧
    |factor.pressure r| < factor.density r ∧ factor.transverse r < factor.density r := by
  obtain ⟨h,i,k,l⟩ := compare v
  obtain ⟨t,u,z⟩ := entries (show 0 < r by linarith)
  have p : 0 < r := by linarith
  have q : 0 < f r := div_pos (sub_pos.mpr v) (by positivity)
  have s : 0 < r^2*a r := by unfold a; positivity
  have w : f r + r^2*a r < 1 := by
    rw [f,a]
    field_simp
    linarith
  have y : 1 < d r := lt_add_of_pos_right 1 h
  have j : c r < d r * c r := lt_mul_of_one_lt_left (h.trans i) y
  have m : b r < d r * b r := lt_mul_of_one_lt_left ((h.trans i).trans k) y
  have x : factor.pressure r < 0 := by linarith only [t,i,k,m]
  refine ⟨x,?_,?_,?_⟩
  · linarith only [j,z,i,mul_lt_mul_of_pos_left w h]
  · rw [u,abs_of_neg x]
    exact lt_add_of_pos_right _ (by positivity)
  have o := lt_mul_of_one_lt_left (sub_pos.mpr k) y
  rcases le_total r 10 with a₁|a₁
  · linarith only [o,l a₁,t,u,z,mul_pos h q,mul_pos h s]
  · have g : 1 ≤ 3*f r := by rw [f]; field_simp; linarith
    linarith only [o,k,t,u,z,mul_le_mul_of_nonneg_left g h.le,mul_pos h s]

theorem dominant : factor.Dominant := by
  intro r p
  obtain ⟨_,a,b,c⟩ := strict (horizon p)
  exact ⟨(abs_nonneg _).trans b.le,b.le,by rw [abs_of_pos a]; exact c.le⟩

theorem bounded : Clocks.FiniteMass factor := by
  refine ⟨9,fun r p => ?_⟩
  have v := horizon ((Optics.peak model).trans p)
  have a : 0 < r := by linarith
  have u : f r ≤ d r*f r := le_mul_of_one_le_left
    (div_nonneg (sub_nonneg.mpr v.le) (by positivity)) (le_add_of_nonneg_right (compare v).1.le)
  simp only [Factor.mass,factor,model,sqrt_sq a.le]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left u _) a.le)
  rw [f]
  field_simp
  linarith

theorem admissible : Clocks.Isolated factor := by
  refine ⟨?_,dominant,bounded⟩
  intro x h
  have k : 0 < x := model.p_pos.trans h
  change ContinuousWithinAt (fun y => j (√y)) _ _
  unfold j
  fun_prop (disch := positivity)

end
end Theory.EventGeometry.Spherical.Radial.Halo
