import FromAxioms.PhotonElimination

/-!
# Derivative expansion of the effective photon equation

The expansion parameter q = -k²/M² is signed. Timelike and spacelike
momenta both occur. After the leading term, each factor k² raises the
order by two. The closed form for the tail is valid even when the
leading symbol annihilates the polarization.
-/
namespace FromAxioms.PhotonExpansion
noncomputable section
open Forces MassiveResponse PhotonAction PhotonElimination

def ratio (M : ℝ) (k : Vec) := -(ksq k) / M^2

/-- Coefficient of (k²)^(n+1) times the Maxwell symbol. -/
def coefficient (M g : ℝ) (n : ℕ) := g^2 * (-1 / M^2)^(n+1)

def term (M g : ℝ) (k A : Vec) (n : ℕ) :=
  (coefficient M g n * ksq k ^ (n+1)) • leading k A

def truncation (M g : ℝ) (k A : Vec) (n : ℕ) :=
  leading k A + ∑ i ∈ Finset.range n, term M g k A i

theorem lowest (M g : ℝ) (k A : Vec) : truncation M g k A 0 = leading k A := by
  simp [truncation]

theorem term_eq (M g : ℝ) (k A : Vec) (n : ℕ) :
    term M g k A n = (g^2 * ratio M k ^ (n+1)) • leading k A := by
  rw [term, coefficient, mul_assoc, ← mul_pow, ratio, div_mul_eq_mul_div, neg_one_mul]

theorem homogeneity (M g t : ℝ) (k A : Vec) (n : ℕ) :
    term M g (t • k) A n = t^(2*n+4) • term M g k A n := by
  have hs : ksq (t • k) = t^2 * ksq k := by
    simp only [ksq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [term, term, hs, order, smul_smul, smul_smul]
  congr 1
  rw [mul_pow, ← pow_mul, show 2*n+4 = 2*(n+1)+2 by omega, pow_add]
  ring

variable {M g : ℝ} {k : Vec}

theorem coefficient_size (M g : ℝ) (n : ℕ) :
    |coefficient M g n| = g^2 / (M^2)^(n+1) := by
  rw [coefficient, abs_mul, abs_of_nonneg (sq_nonneg g), abs_pow, abs_div, abs_neg,
    abs_one, abs_of_nonneg (sq_nonneg M), div_pow, one_pow, mul_one_div]

theorem coefficient_bound (M : ℝ) (hg : |g| < 1) (n : ℕ) :
    |coefficient M g n| ≤ 1 / (M^2)^(n+1) := by
  rw [coefficient_size]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sq_abs g, abs_nonneg g]

theorem below (hk : |ksq k| < M^2) : |ratio M k| < 1 := by
  rw [ratio, abs_div, abs_neg, abs_of_nonneg (sq_nonneg M)]
  exact (div_lt_one ((abs_nonneg _).trans_lt hk)).mpr hk

theorem response_eq (hk : |ksq k| < M^2) (g : ℝ) (A : Vec) :
    effective M g k A = (1 + g^2 * ratio M k / (1 - ratio M k)) • leading k A := by
  have hm := (abs_nonneg _).trans_lt hk
  have hd : 1 - ratio M k = (M^2 + ksq k) / M^2 := by
    rw [ratio, add_div, div_self hm.ne', neg_div, sub_neg_eq_add]
  rw [effective, hd, ratio, ← mul_div_assoc, div_div_div_cancel_right₀ hm.ne', mul_neg, neg_div,
    sub_eq_add_neg]

theorem series (hk : |ksq k| < M^2) (g : ℝ) (A : Vec) :
    HasSum (term M g k A) (effective M g k A - leading k A) := by
  have h : ‖ratio M k‖ < 1 := by rw [Real.norm_eq_abs]; exact below hk
  have hs := ((hasSum_geometric_of_norm_lt_one h).mul_left (g^2 * ratio M k)).smul_const
    (leading k A)
  rw [response_eq hk, add_smul, one_smul, add_sub_cancel_left, div_eq_mul_inv]
  convert hs using 1
  funext n
  rw [term_eq, pow_succ' (ratio M k) n]
  simp only [mul_assoc]

theorem tail (hk : |ksq k| < M^2) (g : ℝ) (A : Vec) (n : ℕ) :
    effective M g k A - truncation M g k A n =
      (g^2 * ratio M k ^ (n+1) / (1 - ratio M k)) • leading k A := by
  have hd := sub_pos.mpr ((le_abs_self _).trans_lt (below hk))
  rw [response_eq hk, truncation, add_smul, one_smul, add_sub_add_left_eq_sub]
  simp_rw [term_eq, pow_succ', ← mul_assoc]
  rw [← Finset.sum_smul, ← Finset.mul_sum, ← sub_smul]
  congr 1
  rw [eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
  linear_combination (g^2 * ratio M k) * geom_sum_mul (ratio M k) n

end
end FromAxioms.PhotonExpansion
