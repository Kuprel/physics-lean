import math.WallSignal

/-!
# Log concavity of the negative tail polynomial

Translate the polynomial by four. Its coefficients, and those of
the difference in the midpoint inequality, have a fixed sign on the
nonnegative quadrant.
-/
namespace Theory.WallGradient
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def tail (s : ℝ) := -polynomial s

variable {s h : ℝ}

theorem tail_pos (p : 4 ≤ s) : 0 < tail s := by
  obtain ⟨y,q,rfl⟩ := exists_nonneg_add_of_le p
  unfold tail polynomial
  ring_nf
  positivity

theorem tail_mono (p : 4 ≤ s) (q : 0 ≤ h) : tail s ≤ tail (s+h) := by
  obtain ⟨y,j,rfl⟩ := exists_nonneg_add_of_le p
  apply sub_nonneg.mp
  unfold tail polynomial
  ring_nf
  positivity

set_option maxHeartbeats 900000 in
theorem midpoint (p : 4 ≤ s) (q : 0 ≤ h) :
    tail s*tail (s+(h+h)) ≤ tail (s+h)^2 := by
  obtain ⟨y,j,rfl⟩ := exists_nonneg_add_of_le p
  apply sub_nonneg.mp
  unfold tail polynomial
  ring_nf
  positivity

theorem tail_quarter (p : 4 ≤ s) : tail (s+1/4) ≤ 5/2*tail s := by
  obtain ⟨y,j,rfl⟩ := exists_nonneg_add_of_le p
  apply sub_nonneg.mp
  unfold tail polynomial
  ring_nf
  positivity

theorem tail_growth (p : 4 ≤ s) : tail (s+1/s) ≤ 5/2*tail s := by
  have t : 1/s ≤ (1:ℝ)/4 := one_div_le_one_div_of_le (by norm_num) p
  have b : 0 < s := by linarith
  have e := tail_mono (show 4 ≤ s+1/s by linarith [one_div_pos.mpr b]) (sub_nonneg.mpr t)
  rw [show s+1/s+(1/4-1/s) = s+1/4 by ring] at e
  exact e.trans (tail_quarter p)

theorem tail_six (p : 9/2 ≤ s) : s^6/150 ≤ tail s := by
  obtain ⟨y,j,rfl⟩ := exists_nonneg_add_of_le p
  apply sub_nonneg.mp
  unfold tail polynomial
  ring_nf
  positivity

theorem tail_bound (p : 4 ≤ s) : s^6/150 ≤ tail (s+(1/s+1/s)) := by
  have t : 0 < s := by linarith
  have j : 9/2 ≤ s+(1/s+1/s) := by
    field_simp
    nlinarith
  apply le_trans _ (tail_six j)
  gcongr
  exact le_add_of_nonneg_right (by positivity)

end
end Theory.WallGradient
