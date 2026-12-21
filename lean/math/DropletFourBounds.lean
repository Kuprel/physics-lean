import math.DropletFourRatios

/-!
# A test that allows a specified relative error on every power

The same data constrain two independent ratios. Use the worst
possible distortion in opposite directions for the two ratios.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


variable {δ s x y a b c d : ℝ} {N : ℕ}

theorem ratio_lower (p : 0 < a) (_q : 0 < b) (t : 0 < d)
    (_h : 0 ≤ δ) (k : δ < 1) (u : within δ c a) (v : within δ d b) :
    (1-δ)/(1+δ) * (a/b) ≤ c/d := by
  rw [div_mul_div_comm]
  exact div_le_div₀ ((mul_pos (sub_pos.mpr k) p).le.trans u.1) u.1 t v.2

theorem ratio_upper (p : 0 < a) (q : 0 < b) (h : 0 ≤ δ) (k : δ < 1)
    (u : within δ c a) (v : within δ d b) :
    c/d ≤ (a/b) / ((1-δ)/(1+δ)) := by
  rw [show (a/b) / ((1-δ)/(1+δ)) = (1+δ)*a/((1-δ)*b) by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring]
  exact div_le_div₀ (by positivity) u.2 (mul_pos (sub_pos.mpr k) q) v.1

theorem infeasible (p : 0 < a) (q : 0 < y) (u : a ≤ x) (v : y ≤ b)
    (t : 0 < 4*a-3*b) (k : b^2 < a*(4*a-3*b)^2) : ¬feasibleRatios x y := by
  apply not_le.mpr
  apply lt_of_le_of_lt (pow_le_pow_left₀ q.le v 2)
  apply k.trans_le
  exact mul_le_mul u (pow_le_pow_left₀ t.le (by linarith only [u,v]) _)
    (sq_nonneg _) (p.le.trans u)

theorem fails_at (hn : 6 ≤ N) (h : 0 ≤ δ) (k : δ < 1)
    (z : s = (1-δ)/(1+δ)) (t : 0 < 4*s^2*outer N-3*innerRatio N)
    (r : innerRatio N ^ 2 < s*outer N*(4*s^2*outer N-3*innerRatio N)^2) :
    ¬compatible N four δ := by
  rintro ⟨μ,g,l,w,e⟩
  have ps : 0 < s := z.symm ▸ div_pos (sub_pos.mpr k) (by positivity)
  have pe (i j) : 0 < estimated μ g N i j := mul_pos (w _) (div_pos (l.pos _) (l.pos _))
  have t62 : 0 < target N 6 2 := target_pos (by decide) (by decide) hn (by decide)
  have t63 : 0 < target N 6 3 := target_pos (by decide) (by decide) hn (by decide)
  have t22 : 0 < target N 2 2 := target_pos (by decide) (by decide) (by omega) (by decide)
  have t33 : 0 < target N 3 3 := target_pos (by decide) (by decide) (by omega) (by decide)
  have u := ratio_lower t62 t22 (pe 2 2) h k (e (6,2) (by decide)) (e (2,2) (by decide))
  have v := ratio_upper t63 t33 h k (e (6,3) (by decide)) (e (3,3) (by decide))
  rw [outer_eq hn,← z] at u
  rw [inner_eq hn,← z] at v
  apply infeasible (mul_pos ps (outer_pos hn)) (div_pos (pe _ _) (pe _ _)) u v _ _ (l.ratios w hn)
  · field_simp
    linarith only [t]
  field_simp
  linarith only [r]

end
end Theory.Droplet.MomentFit
