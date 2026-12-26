import math.PressureSlope

/-!
# Differentiating the leading inverse power at small positive scales

For a function with a monotone derivative, leading power asymptotics
determine the leading derivative even if the remainder is known only
pointwise.
-/

set_option autoImplicit false

namespace Theory.PressureSlope
noncomputable section
open Filter Topology Set


variable {p a : ℝ → ℝ} {t c : ℝ} {n : ℕ}

theorem supports_of_falling (d : ∀ x, 0 < x → HasDerivAt p (-a x) x)
    (m : AntitoneOn a (Ioi 0)) (q : 0 < t) : Supports (Ioi 0) p t (-a t) := by
  have between (x y : ℝ) (b : 0 < x) (u : x < y) :
      ∃ z ∈ Ioo x y, -a z * (y-x) = p y - p x := by
    obtain ⟨z,h,e⟩ := exists_hasDerivAt_eq_slope p (fun r => -a r) u
      (fun r k => (d r (b.trans_le k.1)).continuousAt.continuousWithinAt)
      (fun r k => d r (b.trans k.1))
    exact ⟨z,h,(eq_div_iff (sub_pos.mpr u).ne').mp e⟩
  intro y hy
  rcases lt_trichotomy t y with h|h|h
  · obtain ⟨z,u,e⟩ := between t y q h
    rw [← e]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (m q (q.trans u.1) u.1.le))
      (sub_nonneg.mpr h.le)
  · simp [h]
  obtain ⟨z,u,e⟩ := between y t hy h
  have v := mul_le_mul_of_nonneg_right (m (mem_Ioi.mpr ((mem_Ioi.mp hy).trans u.1)) q u.2.le)
    (sub_nonneg.mpr h.le)
  linarith only [e,v]

theorem leading_inverse (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Supports (Ioi 0) p t (-a t))
    (lim : Tendsto (fun r => r^n * p r) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun r => r^(n+1) * a r) (𝓝[>] 0) (𝓝 (n*c)) := by
  let F (r s : ℝ) := r^n * p (r*s)
  have point (s : ℝ) (q : s ∈ Ioi (0:ℝ)) :
      Tendsto (fun r => F r s) (𝓝[>] 0) (𝓝 (c/s^n)) := by
    have hs := mem_Ioi.mp q
    have e : Tendsto (fun r : ℝ => r*s) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      have z : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      refine ⟨by simpa using z.mul_const s,?_⟩
      filter_upwards [self_mem_nhdsWithin] with r b using mul_pos (mem_Ioi.mp b) hs
    refine ((lim.comp e).div_const (s^n)).congr' (Eventually.of_forall fun r => ?_)
    change (r*s)^n * p (r*s) / s^n = r^n * p (r*s)
    rw [mul_pow]
    field_simp
  have reg : HasDerivAt (fun s : ℝ => c/s^n) (-(n*c)) 1 := by
    convert (hasDerivAt_const (1:ℝ) c).div ((hasDerivAt_id' (1:ℝ)).pow n)
      (by simp) using 1 <;> first | rfl | simp [mul_comm]
  have g : Tendsto (fun r : ℝ => -(r^(n+1)*a r)) (𝓝[>] 0) (𝓝 (-(n*c))) := by
    apply response (f:=F) (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)) point _ reg
    filter_upwards [self_mem_nhdsWithin,h] with r b e
    intro s v
    have z := mul_le_mul_of_nonneg_left (e (r*s) (mul_pos (mem_Ioi.mp b) v))
      (pow_nonneg (mem_Ioi.mp b).le n)
    dsimp [F]
    rw [mul_one,pow_succ]
    linarith only [z]
  simpa using g.neg

theorem inverse_derivative (d : ∀ r, 0 < r → HasDerivAt p (-a r) r)
    (m : AntitoneOn a (Ioi 0)) (lim : Tendsto (fun r => r^n * p r) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun r => r^(n+1) * a r) (𝓝[>] 0) (𝓝 (n*c)) :=
  leading_inverse (by filter_upwards [self_mem_nhdsWithin] with _ b using supports_of_falling d m b) lim


end
end Theory.PressureSlope
