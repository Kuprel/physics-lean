import math.DropletSeven
import math.DropletMomentOrder

/-!
# The obstruction polynomials at arbitrary rank

Write N = m+7. Multiplying column k by N^k/m! leaves a polynomial of
degree at most seven in m. The same nonnegative polynomial in the
radial variable, with the dilation 7/N, excludes a positive moment fit
at every N ≥ 7. For the two-reading test a second polynomial has
positive coefficients after shifting the origin to N = 26.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe

def rising (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => rising x k * (x+k+1)

theorem factorial_split (m j : ℕ) :
    ((m+j).factorial:ℝ) = m.factorial*rising m j := by
  induction j with
  | zero => simp [rising]
  | succ j ih =>
    rw [show m+(j+1) = m+j+1 by omega,Nat.factorial_succ,rising]
    push_cast
    rw [ih]
    ring

def poly (x : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1),
    (-1:ℝ)^j * rising x (7-k+j) * (x+7)^(k-j) / j.factorial

theorem polynomial (m k : ℕ) (hk : k ≤ 7) :
    (m+7:ℝ)^k * column (m+7) k = m.factorial * poly m k := by
  rw [column,poly,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h := Finset.mem_range.mp hj
  have hkj : j ≤ k := by omega
  rw [show m+7-k+j = m+(7-k+j) by omega,factorial_split]
  push_cast
  rw [show (m+7:ℝ)^k = (m+7:ℝ)^(k-j)*(m+7:ℝ)^j by
    rw [← pow_add,Nat.sub_add_cancel hkj]]
  field_simp

/- Negating the witness gives a polynomial with strictly positive
coefficients in N−7. -/
set_option maxHeartbeats 2400000 in
theorem cert_sign (x : ℝ) (hx : 0 ≤ x) :
    test (fun j => 7^j * poly x (7-j)) < 0 := by
  rw [← neg_pos]
  norm_num [test,poly,Finset.sum_range_succ,Nat.factorial,rising]
  ring_nf
  linarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
    pow_nonneg hx 6, pow_nonneg hx 7]

set_option maxHeartbeats 2400000 in
theorem pair_sign (x : ℝ) (hx : 0 ≤ x) :
    poly (x+19) 3 * poly (x+19) 6 < poly (x+19) 4 * poly (x+19) 5 := by
  rw [← sub_pos]
  norm_num [poly,Finset.sum_range_succ,Nat.factorial,rising]
  ring_nf
  linarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
    pow_nonneg hx 6, pow_nonneg hx 7, pow_nonneg hx 8, pow_nonneg hx 9,
    pow_nonneg hx 10, pow_nonneg hx 11, pow_nonneg hx 12, pow_nonneg hx 13,
    pow_nonneg hx 14]

theorem rank_test (m : ℕ) :
    test (fun j => (7/(m+7:ℝ))^j * column (m+7) (7-j)) < 0 := by
  let r := (m.factorial:ℝ)/(m+7:ℝ)^7
  have a (j : ℕ) (h : j ≤ 7) :
      (7/(m+7:ℝ))^j * column (m+7) (7-j) = r*(7^j*poly m (7-j)) := by
    unfold r
    rw [div_pow,show (m+7:ℝ)^7 = (m+7:ℝ)^j*(m+7:ℝ)^(7-j) by
      rw [← pow_add,Nat.add_sub_of_le h]]
    have k := polynomial m (7-j) (by omega)
    field_simp
    linear_combination k
  have e : test (fun j => (7/(m+7:ℝ))^j * column (m+7) (7-j)) =
      r*test (fun j => 7^j*poly m (7-j)) := by
    rw [← scale_test]
    simp only [test,a 0 (by decide),a 1 (by decide),a 2 (by decide),a 3 (by decide),
      a 4 (by decide),a 5 (by decide),a 7 (by decide)]
  rw [e]
  exact mul_neg_of_pos_of_neg (by unfold r; positivity) (cert_sign m (by positivity))

theorem pair_fails {N : ℕ} (hn : 26 ≤ N) : ¬fits N {(6,2),(5,2)} := by
  obtain ⟨m,rfl⟩ : ∃ m, N = m+7 := ⟨N-7,by omega⟩
  intro h
  have b := necessary h (by decide)
  rw [target,target,div_le_div_iff₀ (positive (by omega) (by decide))
    (positive (by omega) (by decide))] at b
  change column (m+7) 4 * column (m+7) 5 ≤ column (m+7) 3 * column (m+7) 6 at b
  have e (i j : ℕ) (hi : i ≤ 7) (hj : j ≤ 7) (s : i+j = 9) :
      (m+7:ℝ)^9 * (column (m+7) i * column (m+7) j) =
      (m.factorial:ℝ)^2 * (poly m i * poly m j) := by
    rw [← s,pow_add,sq]
    rw [show ∀ a b c d : ℝ, a*b*(c*d) = (a*c)*(b*d) by intros; ring,
      polynomial m i hi,polynomial m j hj]
    ring
  have k := mul_le_mul_of_nonneg_left b (show 0 ≤ (m+7:ℝ)^9 by positivity)
  rw [e 4 5 (by decide) (by decide) (by decide),e 3 6 (by decide) (by decide) (by decide),
    mul_le_mul_iff_right₀ (by positivity : 0 < (m.factorial:ℝ)^2)] at k
  have p := pair_sign ((m:ℝ)-19) (by
    have r : 19 ≤ m := by omega
    exact sub_nonneg.mpr (by exact_mod_cast r))
  rw [sub_add_cancel] at p
  exact p.not_ge k

end
end Theory.Droplet.MomentFit
