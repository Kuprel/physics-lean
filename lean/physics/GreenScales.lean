import math.GreenScales

/-!
# Mass decomposition of the covariance

The difference G(m) − G(M) is positive both entrywise and as a matrix.
Its diagonal grows at most linearly in the number of mass doublings.
The missing part of the fourth covariance power has summable row norm
tending to zero uniformly in mesh and volume.
-/
namespace Theory.GreenScales
open UniformGreen MassiveGreen QuarticLattice Finset Matrix
noncomputable section
variable {n : ℕ} {m M : ℝ}

def errorConstant := 8 * (GreenPowers.level 2 ^ 5 + GreenPowers.level 0)

private theorem polynomial {x y : ℝ} (p : 0 ≤ M) :
    M * (x^4 - (x-y)^4) ≤ 2 * ((x^3)^2 + (M*y)^2) := by
  have a : 0 ≤ 6*x^2-4*x*y+y^2 := by
    linarith only [sq_nonneg (2*x-y),sq_nonneg x]
  linarith only [sq_nonneg (x^3 - M*y),mul_nonneg p (mul_nonneg (sq_nonneg y) a)]

/-- Removing the covariance of the heavy field changes the fourth
Wick contraction by O(1/M), uniformly in both cutoffs. -/
theorem error (hm : 1 ≤ m) (le : m ≤ M) (j : Site n) :
    M * spacing n^2 * (∑ i, (green m j i^4 - (green m j i - green M j i)^4)) ≤
      errorConstant := by
  have hp := zero_lt_one.trans_le hm
  have p := hp.trans_le le
  have r := sum_le_sum (s := univ) (fun i _ =>
    polynomial (x := green m j i) (y := green M j i) p.le)
  simp only [← Finset.mul_sum,sum_add_distrib,mul_pow M] at r
  have a : (m*spacing n)^2 * (∑ i, (green m j i^3)^2) ≤ 4 * GreenPowers.level 2 ^ 5 :=
    bound hp (fits hm n) j 2
  have b : (M*spacing n)^2 * (∑ i, (green M j i)^2) ≤ 4 * GreenPowers.level 0 := by
    simpa only [zero_add,pow_one,Nat.mul_zero] using bound p (fits (hm.trans le) n) j 0
  have w : spacing n^2 ≤ (m*spacing n)^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hm)
  have z := (mul_le_mul_of_nonneg_right w (sum_nonneg
    (s := univ) (fun i _ => sq_nonneg (green m j i^3)))).trans a
  unfold errorConstant
  linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg (spacing n)),z,b]

end
end Theory.GreenScales
