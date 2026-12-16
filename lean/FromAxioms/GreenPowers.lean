import FromAxioms.GridVariation

/-!
# Power bounds for the massive square-lattice covariance

Above level K truncate x^(k+1) by subtracting K^(k+1). Testing the
Green equation with x/(K+x) pays for the difference of the truncated
powers on every bond. Taking K proportional to (k+1)² allows their
contribution in the two-dimensional variation estimate to be absorbed.
-/
namespace FromAxioms.GreenPowers
open MassiveGreen QuarticLattice GridVariation Finset Real
noncomputable section

def level (k : ℕ) : ℝ := 256*((k:ℝ)+1)^2
def high (k : ℕ) (x : ℝ) := max (x^(k+1) - level k ^ (k+1)) 0
def power (k : ℕ) (x : ℝ) := (x^(k+1))^2

theorem large (k : ℕ) : 64 ≤ level k := by
  unfold level
  nlinarith only [show (0:ℝ) ≤ k by positivity,sq_nonneg (k:ℝ)]

theorem pos (k : ℕ) : 0 < level k := lt_of_lt_of_le (by norm_num) (large k)

theorem high_dom (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    64 * (high k x)^2 ≤ x * power k x := by
  rcases le_total x (level k) with l|l
  · rw [high,max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hx l _))]
    simp only [power]
    norm_num
    positivity
  have a : high k x ≤ x^(k+1) :=
    max_le (sub_le_self _ (pow_nonneg (pos k).le _)) (pow_nonneg hx _)
  exact mul_le_mul ((large k).trans l)
    (pow_le_pow_left₀ (le_max_right _ _) a 2) (sq_nonneg _) hx

theorem low (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    power k x ≤ 2 * level k ^ (2*k+1) * x + 2 * (high k x)^2 := by
  have p : power k x = x^(2*k+1) * x := by
    rw [power,← pow_mul,← pow_succ,show (k+1)*2 = 2*k+1+1 by omega]
  rcases le_total x (level k) with l|l
  · rw [p]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx l (2*k+1)) hx,
      mul_nonneg (pow_nonneg hx (2*k+1)) hx,sq_nonneg (high k x)]
  have q : (level k ^ (k+1))^2 ≤ level k ^ (2*k+1) * x := by
    rw [← pow_mul,show (k+1)*2 = (2*k+1)+1 by omega,pow_succ]
    exact mul_le_mul_of_nonneg_left l (pow_nonneg (pos k).le _)
  rw [high,max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ (pos k).le l _)),power]
  nlinarith only [q,sq_nonneg (x^(k+1) - 2*level k ^ (k+1))]

private theorem increment (k : ℕ) {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    x^(k+1) - y^(k+1) ≤ ((k:ℝ)+1) * x^k * (x-y) := by
  have hx := hy.trans h
  induction k with
  | zero => simp
  | succ k ih =>
    have a := mul_le_mul_of_nonneg_left ih hx
    have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy h (k+1)) (sub_nonneg.mpr h)
    rw [Nat.cast_succ]
    simp only [pow_succ] at a b ⊢
    linarith only [a,b]

private theorem one_edge (k : ℕ) {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    64*(high k x - high k y)^2 ≤ energy (level k) x y * power k x := by
  have hx := hy.trans h
  have hk := pos k
  have nn := energy_nonneg hk hx hy
  by_cases u : x ≤ level k
  · rw [high,high,max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hx u _)),
      max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hy (h.trans u) _))]
    unfold power
    norm_num
    positivity
  have ux := le_of_not_ge u
  have a : 0 ≤ high k x - high k y :=
    sub_nonneg.mpr (max_le_max (sub_le_sub (pow_le_pow_left₀ hy h _) le_rfl) le_rfl)
  have b : high k x - high k y ≤ x^(k+1)-y^(k+1) := by
    rw [high,max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ hk.le ux _)),high]
    linarith only [le_max_left (y^(k+1)-level k^(k+1)) 0]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ a (b.trans (increment k hy h)) 2) (by norm_num)) ?_
  rw [energy_eq hk hx hy,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have c : (level k+x)*(level k+y) ≤ (2*x)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left c (by positivity)).trans (le_of_eq ?_)
  rw [power,pow_succ,level]
  ring

theorem edge (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    64*|high k x - high k y|^2 ≤ energy (level k) x y * (power k x + power k y) := by
  rw [sq_abs]
  have e := energy_nonneg (pos k) hx hy
  rcases le_total y x with h|h
  · exact (one_edge k hy h).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) e)
  rw [sub_sq_comm,show energy (level k) x y = energy (level k) y x by unfold energy; ring]
  exact (one_edge k hx h).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sq_nonneg _)) (energy_nonneg (pos k) hy hx))

end
end FromAxioms.GreenPowers
