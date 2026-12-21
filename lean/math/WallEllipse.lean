import math.WallSharp

/-!
# The exact row inequality for a fixed captured fraction

Let the number of copies tend to infinity after the ordered box
limits. The optimized test gives a stronger necessary lower bound
on the energy rate than squaring the fraction alone.
-/
namespace Theory.WallBessel
noncomputable section
set_option autoImplicit false

open UnsolvedTargets.Infrared Filter Topology WallVisibility Real

variable {V t B U D ε b : ℝ} {N : ℕ}

theorem enlarge (v : 0 < V) {q W : ℝ} (p : 0 < W) (r : ε*V ≤ q)
    (w : W^2 ≤ D*t) (a : Limit V (W^2*U) (q - V/N)) :
    Limit 1 (D*(t*U/V)) (ε - 1/(N:ℝ)) := by
  have u : 0 ≤ W^2*U := by simpa using a 1 zero_le_one le_rfl
  have e := mul_le_mul_of_nonneg_right w (nonneg_of_mul_nonneg_right u (sq_pos_of_pos p))
  intro s l h
  have m : 0 ≤ 1-s^2 := by nlinarith
  apply le_of_mul_le_mul_right _ v
  rw [add_mul,mul_one,mul_assoc,mul_assoc s,mul_assoc D,div_mul_cancel₀ _ v.ne',
    sub_mul ε,one_div,← div_eq_inv_mul]
  refine ((mul_le_mul_of_nonneg_left (sub_le_sub r le_rfl) m).trans (a s l h)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by rwa [← mul_assoc]) l)

theorem fixed_row {p : Wall} {U : Box → ℝ} (h : rows p U) (d : 0 < D) (e : 0 < ε)
    (n : 0 < N) : ∀ᶠ x in late, p.captures D ε x →
      Limit 1 (D*(time x*U x/p.total x)) (ε - 1/(N:ℝ)) := by
  filter_upwards [h ((N:ℝ)^2*D) (by positivity)] with x y
  rintro ⟨v,w,k,m,q,o,g⟩
  have u : ((N:ℝ)*(2*w))^2 ≤ (N:ℝ)^2*D*time x := by
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left m (sq_nonneg _)
  exact enlarge v (by positivity : 0 < 2*(w:ℝ)) g m (y N w n k u q o ((mul_pos e v).trans_le g))

theorem fixed_limit {p : Wall} {U : Box → ℝ} (h : rows p U) (d : 0 < D) (e : 0 < ε)
    (r : Tendsto (fun x => time x*U x/p.total x) late (𝓝 b))
    (c : ∃ᶠ x in late, p.captures D ε x) : Limit 1 (D*b) ε := by
  intro s l a
  have k : Tendsto (fun n : ℕ => ε - 1/(n:ℝ)) atTop (𝓝 ε) := by
    simpa only [sub_zero] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_sub ε
  apply le_of_tendsto ((k.const_mul (1-s^2)))
  filter_upwards [eventually_gt_atTop 0] with N n
  apply ge_of_tendsto_of_frequently (((r.const_mul D).const_mul s).const_add ((1-s)^2*1))
  exact (c.and_eventually (fixed_row h d e n)).mono fun _ u => u.2 u.1 s l a

def penalty (ε : ℝ) := 2*(1-√(1-ε^2))

theorem required (h : Limit 1 B ε) (p : 0 < ε) : penalty ε ≤ B := by
  have d : 0 ≤ B := by simpa using h 1 zero_le_one le_rfl
  rcases le_total B 2 with a|a
  · have m := h.ellipse zero_lt_one p.le d (by linarith)
    have w : (1-B/2)^2 ≤ 1-ε^2 := by linarith
    have t := le_sqrt_of_sq_le w
    unfold penalty
    linarith
  unfold penalty
  linarith only [a,sqrt_nonneg (1-ε^2)]

theorem stronger (p : 0 < ε) (a : ε ≤ 1) : ε^2 < penalty ε := by
  have w : 0 ≤ 1-ε^2 := by nlinarith
  have t := sq_sqrt w
  have f : √(1-ε^2) ≠ 1 := by
    intro u
    rw [u] at t
    nlinarith
  unfold penalty
  linarith only [t,sq_pos_of_ne_zero (sub_ne_zero.mpr f)]

end
end Theory.WallBessel
