import FromAxioms.UniformGreen

/-!
# Mass decomposition of the covariance

The difference G(m) − G(M) is positive both entrywise and as a matrix.
Its diagonal grows at most linearly in the number of mass doublings.
The missing part of the fourth covariance power has summable row norm
tending to zero uniformly in mesh and volume.
-/
namespace FromAxioms.GreenScales
open UniformGreen MassiveGreen QuarticLattice Finset Matrix
noncomputable section
variable {n : ℕ} {m M : ℝ}

theorem symmetric (hm : 0 < m) (i j : Site n) :
    green m j i = green m i j := by
  exact (star_trivial _).symm.trans ((positive n hm).inv.isHermitian.apply j i)

private theorem identity (n : ℕ) (hm : 0 < m) (hM : 0 < M) :
    (precision n m)⁻¹ - (precision n M)⁻¹ =
      ((M^2 - m^2) * spacing n^2) • ((precision n m)⁻¹ * (precision n M)⁻¹) := by
  have e : precision n M - precision n m =
      ((M^2 - m^2) * spacing n^2) • (1 : Matrix (Site n) (Site n) ℝ) := by
    unfold precision
    rw [add_sub_add_right_eq_sub,← sub_smul,mul_pow,mul_pow,sub_mul]
  rw [Matrix.inv_sub_inv (iff_of_true (positive n hm).isUnit (positive n hM).isUnit),
    e,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]

theorem difference (hm : 0 < m) (hM : 0 < M) (i j : Site n) :
    green m j i - green M j i =
      (M^2 - m^2) * spacing n^2 * ∑ k, green m i k * green M j k := by
  change ((precision n m)⁻¹ - (precision n M)⁻¹) i j = _
  rw [identity n hm hM,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  congr 1
  exact sum_congr rfl (fun k _ => by rw [symmetric hm]; rfl)

theorem anti (hm : 0 < m) (le : m ≤ M) (j i : Site n) : green M j i ≤ green m j i := by
  have hp := hm.trans_le le
  rw [← sub_nonneg,difference hm hp]
  exact mul_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _))
    (sum_nonneg fun _ _ => mul_nonneg (nonneg hm _ _) (nonneg hp _ _))

theorem positive_difference (n : ℕ) (hm : 0 < m) (le : m ≤ M) :
    ((precision n m)⁻¹ - (precision n M)⁻¹).PosSemidef := by
  let A := (precision n m)⁻¹
  let B := (precision n M)⁻¹
  let d := (M^2 - m^2) * spacing n^2
  have hd : 0 ≤ d := mul_nonneg (by nlinarith) (sq_nonneg _)
  have a : A.PosSemidef := (positive n hm).inv.posSemidef
  have b : Bᴴ = B := (positive n (hm.trans_le le)).inv.isHermitian
  have u := posSemidef_conjTranspose_mul_self B
  have v := a.conjTranspose_mul_mul_same B
  rw [b] at u v
  have e : A - B = d • (A*B) := identity n hm (hm.trans_le le)
  have r : A * B = B * B + d • (B*A*B) := by
    rw [add_comm (B*B),← sub_eq_iff_eq_add,← Matrix.sub_mul]
    have g : A - B = d • (B*A) := by
      have t := congrArg Matrix.conjTranspose e
      simpa only [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_mul,
        b,show Aᴴ = A from a.isHermitian] using t
    rw [g,Matrix.smul_mul]
  change (A-B).PosSemidef
  rw [e,r]
  exact (u.add (v.smul hd)).smul hd

theorem octave (hm : 1 ≤ m) (j : Site n) :
    green m j j - green (2*m) j j ≤ 3072 := by
  have hp := zero_lt_one.trans_le hm
  rw [difference hp (by positivity)]
  have p : (2*m)^2 - m^2 = 3*m^2 := by ring
  rw [p,mul_assoc 3,← mul_pow,mul_assoc 3]
  have a := bound hp (fits hm n) j 0
  norm_num [GreenPowers.level] at a
  have h (i) : green m j i * green (2*m) j i ≤ (green m j i)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (anti hp (by linarith) j i) (nonneg hp j i)
  have h' := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ => h i)
    (sq_nonneg (m * spacing n))
  linarith only [a,h']

theorem diagonal (hm : 1 ≤ m) (j : Site n) (k : ℕ) :
    green m j j - green (2^k*m) j j ≤ 3072*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := octave (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)) hm) j
    rw [pow_succ',mul_assoc,Nat.cast_succ]
    linarith only [ih,h]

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
end FromAxioms.GreenScales
