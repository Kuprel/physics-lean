import math.DropletMinimal

/-!
# The exact uniform relative error margin of the two-reading rank test
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe

def pairMargin : ℝ := 10306/13758533

set_option maxHeartbeats 4200000 in
theorem margin_sign (x : ℝ) (hx : 0 ≤ x) :
    (1+pairMargin)*(poly (x+19) 3 * poly (x+19) 6) ≤
    (1-pairMargin)*(poly (x+19) 4 * poly (x+19) 5) := by
  rw [← sub_nonneg]
  norm_num [poly,Finset.sum_range_succ,Nat.factorial,rising,pairMargin]
  ring_nf
  linarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
    pow_nonneg hx 6, pow_nonneg hx 7, pow_nonneg hx 8, pow_nonneg hx 9,
    pow_nonneg hx 10, pow_nonneg hx 11, pow_nonneg hx 12, pow_nonneg hx 13,
    pow_nonneg hx 14]

theorem comparison {N : ℕ} (hn : 26 ≤ N) :
    (1+pairMargin)*target N 5 2 ≤ (1-pairMargin)*target N 6 2 := by
  obtain ⟨m,rfl⟩ : ∃ m, N = m+7 := ⟨N-7,by omega⟩
  have e (i j : ℕ) (hi : i ≤ 7) (hj : j ≤ 7) (s : i+j = 9) :
      (m+7:ℝ)^9 * (column (m+7) i * column (m+7) j) =
      (m.factorial:ℝ)^2 * (poly m i * poly m j) := by
    rw [← s,pow_add,sq]
    rw [show ∀ a b c d : ℝ, a*b*(c*d) = (a*c)*(b*d) by intros; ring,
      polynomial m i hi,polynomial m j hj]
    ring
  have p := margin_sign ((m:ℝ)-19) (by
    have r : 19 ≤ m := by omega
    exact sub_nonneg.mpr (by exact_mod_cast r))
  rw [sub_add_cancel] at p
  rw [target,target,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (positive (by omega) (by decide)) (positive (by omega) (by decide)),
    mul_assoc,mul_assoc (1-pairMargin),← mul_le_mul_iff_right₀ (by positivity : 0 < (m+7:ℝ)^9),
    mul_left_comm _ (1+pairMargin),mul_left_comm _ (1-pairMargin),
    e 3 6 (by decide) (by decide) (by decide),e 4 5 (by decide) (by decide) (by decide)]
  linarith only [mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ (m.factorial:ℝ)^2)]

theorem pair_noise {N : ℕ} (hn : 26 ≤ N) {δ : ℝ} (d : δ < pairMargin) :
    ¬compatible N {(6,2),(5,2)} δ := by
  rintro ⟨μ,g,l,w,e⟩
  have a := (e (6,2) (by simp)).1
  have b := (e (5,2) (by simp)).2
  have r : estimated μ g N 6 2 ≤ estimated μ g N 5 2 :=
    mul_le_mul_of_nonneg_left (l.ordered 2 (show N-6 ≤ N-5 by omega)) (w _).le
  have j : 0 < target N 5 2 := target_pos (by decide) (by decide) (by omega) (by decide)
  have k : 0 < target N 6 2 := target_pos (by decide) (by decide) (by omega) (by decide)
  have z : (1-δ)*target N 6 2 ≤ (1+δ)*target N 5 2 := a.trans (r.trans b)
  linarith only [comparison hn,z,mul_pos (sub_pos.mpr d) (add_pos j k)]

end
end Theory.Droplet.MomentFit
