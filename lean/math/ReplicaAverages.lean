import Mathlib
import math.Irreducible

/-!
# Continuing normalized replica moments from integer data

Write q = n - 1 and A ≥ 0. The proposed moments are
exp(-A (q+1-1/(q+1))). They are obtained by averaging x^q at x = exp(-A)
after multiplication by k independent uniform variables on [0,1], then
taking a Poisson mixture with mean A. Both operations preserve uniform
approximation error. This gives uniqueness in the class of spectral
moments without choosing an interpolation between the integers.
-/
namespace Theory.ReplicaAverages
open MeasureTheory Real Set
noncomputable section

def power (q : ℝ) (k : ℕ) (x : ℝ) := x^q / (q+1)^k
def poly (p : Polynomial ℝ) (k : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * power i k x
def weight (A : ℝ) (k : ℕ) := exp (-A) * (A^k / k.factorial)
def moment (A q : ℝ) := exp (-A * (q+1-1/(q+1)))
def value (p : Polynomial ℝ) (A : ℝ) :=
  ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * moment A i

variable {q A ε : ℝ}

theorem average (hq : 0 ≤ q) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in (0:ℝ)..1, power q k (x*y)) = power q (k+1) x := by
  have e : (∫ y in (0:ℝ)..1, power q k (x*y)) =
      ∫ y in (0:ℝ)..1, (x^q*y^q)/(q+1)^k := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro y hy
    exact congrArg (fun z => z / (q+1)^k) (Real.mul_rpow (z:=q) hx hy.1)
  rw [e,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < q)),Real.one_rpow,Real.zero_rpow (by positivity),
    sub_zero,power,pow_succ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem cont (hq : 0 ≤ q) (k : ℕ) (x : ℝ) : Continuous (fun y => power q k (x*y)) :=
  ((Real.continuous_rpow_const hq).comp (continuous_const.mul continuous_id)).div_const _

theorem poly_avg (p : Polynomial ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in (0:ℝ)..1, poly p k (x*y)) = poly p (k+1) x := by
  unfold poly
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    ((cont (Nat.cast_nonneg i) k x).intervalIntegrable _ _).const_mul (p.coeff i))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [intervalIntegral.integral_const_mul,average (Nat.cast_nonneg i) k hx]

theorem uniform (hq : 0 ≤ q) (p : Polynomial ℝ)
    (he : ∀ x ∈ Icc (0:ℝ) 1, |p.eval x - x^q| < ε) (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |poly p k x - power q k x| ≤ ε := by
  induction k generalizing x with
  | zero =>
    simpa [poly,power,Real.rpow_natCast,Polynomial.eval_eq_sum_range] using (he x hx).le
  | succ k ih =>
    have hp : Continuous (fun y => poly p k (x*y)) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (cont (Nat.cast_nonneg i) k x)
    rw [← poly_avg p k hx.1, ← average hq k hx.1,← intervalIntegral.integral_sub
      (hp.intervalIntegrable _ _) ((cont hq k x).intervalIntegrable _ _),← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun y => poly p k (x*y) - power q k (x*y)) (a:=0) (b:=1) (C:=ε) (by
        rw [uIoc_of_le zero_le_one]
        intro y hy
        rw [Real.norm_eq_abs]
        exact ih (x*y) ⟨mul_nonneg hx.1 hy.1.le,mul_le_one₀ hx.2 hy.1.le hy.2⟩)
    simpa using h

theorem poisson (A : ℝ) : HasSum (weight A) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp A).mul_left (exp (-A))
  rw [← Real.exp_eq_exp_ℝ,← exp_add,neg_add_cancel,exp_zero] at h
  exact h

theorem mixture (A q : ℝ) :
    HasSum (fun k => weight A k * power q k (exp (-A))) (moment A q) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (A/(q+1))).mul_left
    (exp (-A) * (exp (-A))^q)
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_mul, ← exp_add, ← exp_add,
    show -A + -A*q + A/(q+1) = -A*(q+1-1/(q+1)) by ring] at h
  refine h.congr_fun fun k => ?_
  rw [weight,power,div_pow,exp_add,Real.exp_mul]
  ring

theorem approx (ha : 0 ≤ A) (hq : 0 ≤ q) (p : Polynomial ℝ)
    (he : ∀ x ∈ Icc (0:ℝ) 1, |p.eval x - x^q| < ε) :
    |value p A - moment A q| ≤ ε := by
  have hp : HasSum (fun k => weight A k * poly p k (exp (-A))) (value p A) := by
    have h := hasSum_sum (s:=Finset.range (p.natDegree+1)) (fun i _ =>
      (mixture A i).mul_left (p.coeff i))
    refine h.congr_fun fun k => ?_
    simp only [poly,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h := hp.sub (mixture A q)
  have w := (poisson A).mul_right ε
  rw [one_mul] at w
  have e (k) := mul_le_mul_of_nonneg_left
    (uniform hq p he k (exp (-A)) ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr ha)⟩)
    (by unfold weight; positivity : 0 ≤ weight A k)
  apply abs_le.mpr
  constructor
  · refine hasSum_le (fun k => ?_) w.neg h
    rw [← mul_sub,← mul_neg]
    have ht := abs_le.mp (uniform hq p he k (exp (-A))
      ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr ha)⟩)
    exact mul_le_mul_of_nonneg_left ht.1 (by unfold weight; positivity)
  · refine hasSum_le (fun k => ?_) h w
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by unfold weight; positivity)).trans (e k)
end
end Theory.ReplicaAverages
