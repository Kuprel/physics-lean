import math.WilsonChebyshev

/-!
# Orthogonal observations of a slowly changing vector

All estimates use a possibly degenerate positive form. The observations
may depend on the vector and may have overlapping supports.
-/

set_option autoImplicit false

namespace Theory.WilsonChebyshev.Form
noncomputable section
open Finset

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
  (p : Form X) {f g : ℕ → X} {a b : ℝ}

/-- A bound for one step gives a quadratic bound at every integer distance. -/
theorem chain_cost (u : ∀ i, p.pair (f (i+1)-f i) (f (i+1)-f i) ≤ a) (k : ℕ) :
    p.pair (f k - f 0) (f k - f 0) ≤ (k:ℝ)^2 * a := by
  induction k with
  | zero => simp
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl|v
    · simpa using u 0
    let x := f n - f 0
    let y := f (n+1) - f n
    have m := p.nonneg (x - (n:ℝ) • y)
    rw [Nat.cast_succ,show f (n+1)-f 0 = x+y by unfold x y; abel]
    change p.pair x x ≤ (n:ℝ)^2 * a at ih
    have h : p.pair y y ≤ a := u n
    simp only [map_sub,map_smul,map_add,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.sub_apply,LinearMap.add_apply] at m ⊢
    have w : (0:ℝ) < n := by exact_mod_cast v
    apply le_of_mul_le_mul_left _ w
    linarith only [m, mul_le_mul_of_nonneg_left ih (show (0:ℝ) ≤ n+1 by positivity),
      mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (n:ℝ)^2+n by positivity)]

theorem twice_pair (x y : X) : 4*p.pair x y ≤ 4*p.pair x x + p.pair y y := by
  have v := p.nonneg ((2:ℝ) • x - y)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,p.symm y x] at v
  linarith only [v]

/-- The sum of squared lengths of orthogonal projections is controlled
by the original length plus the cost of moving to the observation sites. -/
theorem packet_cost (s : Finset ℕ) (K : ℕ)
    (u : ∀ i, p.pair (f (i+1)-f i) (f (i+1)-f i) ≤ a)
    (l : ∀ i ∈ s, i ≤ K)
    (v : ∀ i ∈ s, p.pair (f i) (g i) = b)
    (w : ∀ i ∈ s, p.pair (g i) (g i) = b)
    (z : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p.pair (g i) (g j) = 0) :
    (s.card:ℝ)*b ≤ 2*p.pair (f 0) (f 0) + 2*s.card*(K:ℝ)^2*a := by
  have n := (p.nonneg _).trans (u 0)
  have r (i : ℕ) (h : i ∈ s) :
      3*b ≤ 4*p.pair (f 0) (g i) + 4*(K:ℝ)^2*a := by
    have d : (i:ℝ) ≤ K := by exact_mod_cast l i h
    have o := (p.chain_cost u i).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) d 2) n)
    have x := p.twice_pair (f i-f 0) (g i)
    rw [map_sub,LinearMap.sub_apply,v _ h,w _ h,← map_sub] at x
    linarith only [o,x]
  have e : p.pair (∑ i ∈ s, g i) (∑ i ∈ s, g i) = s.card*b := by
    rw [map_sum p.pair,LinearMap.sum_apply]
    trans ∑ _i ∈ s, b
    · refine sum_congr rfl fun i h => ?_
      rw [map_sum,sum_eq_single_of_mem i h,w _ h]
      intro j y ne
      exact z i h j y ne.symm
    simp
  have y := p.twice_pair (f 0) (∑ i ∈ s, g i)
  rw [e,map_sum,Finset.mul_sum] at y
  have h := Finset.sum_le_sum r
  rw [sum_const,sum_add_distrib,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  linarith only [y,h]


end
end Theory.WilsonChebyshev.Form
