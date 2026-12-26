import math.WilsonSize
import math.WilsonNoiseCount

/-!
# The sizes of the first and second differences

The bounds of `change` contain a product over the lower levels. If the factors belong to L^q for
exponents which grow by the factor 2 from each level to the next lower one, then the product is bounded
by the product of the norms (`prod_small`). So the first difference has the size θ^J k σ and the
second difference has the size θ^(2J) (k σ)² + θ^J (k σ)² V with a small V (`first_size`, `second_size`).
-/

set_option autoImplicit false

namespace Theory.WilsonNoise
open Finset MeasureTheory Theory.WilsonSize Theory.WilsonBump
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem const_small (q : ℕ) {c : ℝ} (hc : 0 ≤ c) : Small μ q (fun _ => c) c :=
  Small.bounded hc aestronglyMeasurable_const fun _ => (Real.norm_of_nonneg hc).le

theorem prod_small {ζ : ℕ → Ω → ℝ} {W : ℕ → ℝ} {c : ℝ} (c0 : 0 ≤ c) (J : ℕ) {q : ℕ} (hq : 1 ≤ q)
    (h : ∀ i < J, Small μ (2^(J-i)*q) (ζ i) (W i)) :
    Small μ q (fun x => ∏ i ∈ range J, (1 + c*ζ i x)) (∏ i ∈ range J, (1 + c*W i)) := by
  induction J generalizing q with
  | zero =>
    simp only [range_zero,prod_empty]
    exact const_small q zero_le_one
  | succ J ih =>
    simp only [prod_range_succ]
    refine Small.mul (ih (q := 2*q) (by omega) fun i hi => ?_) ?_
    · have e : 2^(J-i)*(2*q) = 2^(J+1-i)*q := by
        rw [Nat.sub_add_comm hi.le,pow_succ]
        ring
      rw [e]
      exact h i (by omega)
    · have k := h J (by omega)
      rw [Nat.add_sub_cancel_left,pow_one] at k
      exact (const_small _ zero_le_one).add (by omega) (k.const_mul c0)

theorem half_sum (J : ℕ) : ∑ i ∈ range J, (1/2 : ℝ)^(J-i) ≤ 1 := by
  have e : ∑ i ∈ range J, (1/2 : ℝ)^(J-i) = 1 - (1/2)^J := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_range_succ,Nat.add_sub_cancel_left,pow_one]
      have s : ∑ i ∈ range J, (1/2 : ℝ)^(J+1-i) = (1/2) * ∑ i ∈ range J, (1/2 : ℝ)^(J-i) := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [Nat.sub_add_comm (mem_range.mp hi).le,pow_succ,mul_comm]
      rw [s,ih,pow_succ]
      ring
  rw [e]
  linarith only [(by positivity : (0:ℝ) ≤ (1/2)^J)]

/-- The product is at most 2 if the sizes W_i decrease fast enough. -/
theorem prod_two {W : ℕ → ℝ} {c δ : ℝ} {J : ℕ} (c0 : 0 ≤ c) (W0 : ∀ i < J, 0 ≤ W i)
    (h : ∀ i < J, W i ≤ δ * (1/2)^(J-i)) (hd : 0 ≤ δ) (hc : c * δ ≤ 1/2) :
    ∏ i ∈ range J, (1 + c*W i) ≤ 2 := by
  have a : ∏ i ∈ range J, (1 + c*W i) ≤ ∏ i ∈ range J, Real.exp (c*W i) :=
    prod_le_prod₀ (fun i hi => add_nonneg zero_le_one (mul_nonneg c0 (W0 i (mem_range.mp hi))))
      fun i _ => by
        rw [add_comm]
        exact Real.add_one_le_exp _
  rw [← Real.exp_sum] at a
  refine a.trans ((Real.exp_le_exp.mpr ?_).trans (b := Real.exp (1/2)) ?_)
  · rw [← mul_sum]
    have b : ∑ i ∈ range J, W i ≤ δ := by
      refine (sum_le_sum fun i hi => h i (mem_range.mp hi)).trans ?_
      rw [← mul_sum]
      exact mul_le_of_le_one_right hd (half_sum J)
    exact (mul_le_mul_of_nonneg_left b c0).trans hc
  · have x := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    norm_num at x ⊢
    exact x

variable {a : Ω → ℝ} {ζ : ℕ → Ω → ℝ} {W V : ℕ → ℝ} {c C σ θ v : ℝ} {J k : ℕ}

theorem grow_size (c0 : 0 ≤ c) (hk : 1 ≤ k) (ha : ∀ j, 1 ≤ j → Small μ (2*j) a (j*σ))
    (hW : ∀ i < J, Small μ (2^(J-i)*(64*k)) (ζ i) (W i)) (hP : ∏ i ∈ range J, (1 + c*W i) ≤ 2)
    (hσ : 32*k*σ ≤ 1) : Small μ (32*k) (fun x => grow c (a x) (fun i => ζ i x) J) 4 := by
  have h1 : Small μ (2*(32*k)) (fun x => 1 + a x) 2 :=
    ((const_small _ zero_le_one).add (by omega) (ha (32*k) (by omega))).mono (by
      push_cast
      linarith only [hσ])
  have h2 : Small μ (2*(32*k)) (fun x => ∏ i ∈ range J, (1 + c*ζ i x)) 2 := by
    rw [← mul_assoc]
    exact (prod_small c0 J (by omega) hW).mono hP
  exact (h1.mul h2).mono (by norm_num)

/-- The size of the first differences. -/
theorem first_size (c0 : 0 ≤ c) (θ0 : 0 ≤ θ) (hk : 1 ≤ k)
    (ha : ∀ j, 1 ≤ j → Small μ (2*j) a (j*σ))
    (hW : ∀ i < J, Small μ (2^(J-i)*(64*k)) (ζ i) (W i)) (hP : ∏ i ∈ range J, (1 + c*W i) ≤ 2)
    (hσ : 32*k*σ ≤ 1) : Small μ (2*k) (fun x => θ^J * a x * grow c (a x) (fun i => ζ i x) J)
      (8*(θ^J*(k*σ))) := by
  have g := (grow_size c0 hk ha hW hP hσ).lower (p := 2*(2*k)) (by omega)
  have b := (ha (2*k) (by omega)).const_mul (pow_nonneg θ0 J)
  refine (b.mul g).mono ?_
  push_cast
  exact (by ring : θ^J*(2*k*σ)*4 = 8*(θ^J*(k*σ))).le

/-- The size of the second differences. -/
theorem second_size (c0 : 0 ≤ c) (C0 : 0 ≤ C) (θ0 : 0 ≤ θ) (hk : 1 ≤ k)
    (ha : ∀ j, 1 ≤ j → Small μ (2*j) a (j*σ))
    (hW : ∀ i < J, Small μ (2^(J-i)*(64*k)) (ζ i) (W i)) (hP : ∏ i ∈ range J, (1 + c*W i) ≤ 2)
    (hσ : 32*k*σ ≤ 1) (hV : ∀ i < J, Small μ (8*k) (ζ i) (V i))
    (hv : ∑ i ∈ range J, θ^i * V i ≤ v) :
    Small μ (2*k) (fun x => (θ^J * a x)^2 + θ^J * a x^2 * (grow c (a x) (fun i => ζ i x) J^4 *
      (C * (a x + ∑ i ∈ range J, θ^i * ζ i x))))
        (4*((θ^J)^2*(k*σ)^2) + 4096*(θ^J*(k*σ)^2*(C*(4*(k*σ) + v)))) := by
  have g := grow_size c0 hk ha hW hP hσ
  have sq {f : Ω → ℝ} {q : ℕ} {B : ℝ} (h : Small μ (2*q) f B) : Small μ q (fun x => f x^2) (B^2) := by
    rw [pow_two]
    exact (h.mul h).of_eq fun x => pow_two _
  have g4 : Small μ (2*(4*k)) (fun x => grow c (a x) (fun i => ζ i x) J^4) 256 := by
    have g2 : Small μ (2*(8*k)) (fun x => grow c (a x) (fun i => ζ i x) J^2) (4^2) :=
      sq (q := 2*(8*k)) (by rw [show 2*(2*(8*k)) = 32*k by ring]; exact g)
    have g4 := sq (q := 8*k) g2
    rw [show 2*(4*k) = 8*k by ring]
    exact (g4.of_eq fun x => by rw [← pow_mul]).mono (by norm_num)
  have s : Small μ (2*(4*k)) (fun x => C * (a x + ∑ i ∈ range J, θ^i * ζ i x)) (C * (4*(k*σ) + v)) := by
    refine Small.const_mul (((ha (4*k) (by omega)).add (by omega) (Small.sum (by omega)
      (A := fun i => θ^i * V i) fun i hi => ?_)).mono ?_) C0
    · rw [show 2*(4*k) = 8*k by ring]
      exact (hV i (mem_range.mp hi)).const_mul (pow_nonneg θ0 i)
    · push_cast
      linarith only [hv]
  have r := g4.mul s
  have a2 : Small μ (2*(2*k)) (fun x => θ^J * a x^2) (θ^J * (4*(k*σ))^2) := by
    refine (sq (q := 2*(2*k)) (f := a) (B := 4*(k*σ)) ?_).const_mul (pow_nonneg θ0 J)
    have := ha (4*k) (by omega)
    rw [show 2*(2*(2*k)) = 2*(4*k) by ring]
    push_cast at this
    rwa [mul_assoc] at this
  have a1 : Small μ (2*k) (fun x => (θ^J * a x)^2) ((θ^J * (2*(k*σ)))^2) := by
    refine sq (q := 2*k) (f := fun x => θ^J * a x) (Small.const_mul ?_ (pow_nonneg θ0 J))
    have := ha (2*k) (by omega)
    push_cast at this
    rwa [mul_assoc] at this
  rw [show 4*k = 2*(2*k) by ring] at r
  refine (a1.add (by omega) (a2.mul r)).mono ?_
  exact (by ring : (θ^J * (2*(k*σ)))^2 + θ^J * (4*(k*σ))^2 * (256 * (C * (4*(k*σ) + v))) =
    4*((θ^J)^2*(k*σ)^2) + 4096*(θ^J*(k*σ)^2*(C*(4*(k*σ) + v)))).le

end
end Theory.WilsonNoise
