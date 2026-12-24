import math.WilsonCayley

/-!
# The unitary mean of products

The unitary mean is a Lipschitz function of the members (`mid_lip`). The mean of the products p_i q_i
is the product of the means up to terms of the second order in the distances between the members
(`mid_pair`).
-/

set_option autoImplicit false

namespace Theory.WilsonMidPair
open Finset Theory.WilsonCayley
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

omit [Fintype N] [DecidableEq N] in
theorem part_sub (M M' : Matrix N N ℂ) : part M - part M' = part (M - M') := by
  simp only [part,Matrix.conjTranspose_sub]
  module

theorem cay_res (M : Matrix N N ℂ) :
    (cay M : Matrix N N ℂ) = (2:ℝ) • (1 - part M)⁻¹ - 1 := by
  have a := res_left (part_skew M)
  rw [sub_mul,one_mul,sub_eq_iff_eq_add] at a
  rw [cay_val]
  have b : part M * (1 - part M)⁻¹ = (1 - part M)⁻¹ - 1 := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact a.symm
  rw [b,smul_sub,two_smul ℝ (1 : Matrix N N ℂ)]
  abel

/-- The Cayley transform is Lipschitz. -/
theorem cay_lip (M M' : Matrix N N ℂ) :
    ‖(cay M : Matrix N N ℂ) - (cay M' : Matrix N N ℂ)‖ ≤ ‖M - M'‖ := by
  have h := part_skew M
  have h' := part_skew M'
  have e : (1 - part M)⁻¹ - (1 - part M')⁻¹ =
      (1 - part M)⁻¹ * (part (M - M') * (1 - part M')⁻¹) := by
    have r := res_right h
    have l := res_left h'
    have s : part (M - M') = (1 - part M') - (1 - part M) := by rw [← part_sub]; abel
    rw [s,sub_mul,mul_sub,l,Matrix.mul_one,← Matrix.mul_assoc _ (1 - part M),r,Matrix.one_mul]
  rw [cay_res,cay_res,sub_sub_sub_cancel_right,← smul_sub,e,norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  have a := (norm_res_mul h (part (M - M') * (1 - part M')⁻¹)).trans (norm_mul_res h' _)
  linarith only [a,norm_part (M - M')]

variable {ι : Type*} {s : Finset ι} {o : ι} {u v p q : ι → Uni N}

theorem quot_sub (a b c d : Uni N) : ‖((a⁻¹ * b : Uni N) : Matrix N N ℂ) - (c⁻¹ * d : Uni N)‖ ≤
    ‖(a : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ + ‖(b : Matrix N N ℂ) - (d : Matrix N N ℂ)‖ := by
  have h := norm_mul_sub_mul a⁻¹ b c⁻¹ d
  rwa [norm_inv_sub_inv] at h

/-- **The unitary mean is Lipschitz.** -/
theorem mid_lip (hs : s.Nonempty) : ‖(mid s o u : Matrix N N ℂ) - (mid s o v : Matrix N N ℂ)‖ ≤
    2 * ‖(u o : Matrix N N ℂ) - (v o : Matrix N N ℂ)‖ +
      𝔼 i ∈ s, ‖(u i : Matrix N N ℂ) - (v i : Matrix N N ℂ)‖ := by
  have a := norm_mul_sub_mul (u o) (cay (𝔼 i ∈ s, (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ))) (v o)
    (cay (𝔼 i ∈ s, (((v o)⁻¹ * v i : Uni N) : Matrix N N ℂ)))
  have b := cay_lip (𝔼 i ∈ s, (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ))
    (𝔼 i ∈ s, (((v o)⁻¹ * v i : Uni N) : Matrix N N ℂ))
  rw [← expect_sub_distrib] at b
  have c := (norm_mean (s := s) fun i => (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ) -
    (((v o)⁻¹ * v i : Uni N) : Matrix N N ℂ)).trans
      (expect_le_expect fun i _ => quot_sub (u o) (u i) (v o) (v i))
  rw [expect_add_distrib,expect_const hs] at c
  rw [mid,mid]
  linarith only [a,b,c]

theorem mean_sq (f : ι → ℝ) : (𝔼 i ∈ s, f i)^2 ≤ 𝔼 i ∈ s, f i^2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have c : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have k := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,div_pow,div_le_div_iff₀ (by positivity) c]
  nlinarith only [k,c]

theorem pair_one (ho : p o = 1) (hq : q o = 1) (hs : s.Nonempty) :
    ‖((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - (mid s o p * mid s o q : Uni N)‖ ≤
      13 * (𝔼 i ∈ s, ‖(p i : Matrix N N ℂ) - 1‖^2 + 𝔼 i ∈ s, ‖(q i : Matrix N N ℂ) - 1‖^2) := by
  let a (i : ι) : Matrix N N ℂ := (p i : Matrix N N ℂ) - 1
  let b (i : ι) : Matrix N N ℂ := (q i : Matrix N N ℂ) - 1
  let α : ℝ := 𝔼 i ∈ s, ‖a i‖^2
  let β : ℝ := 𝔼 i ∈ s, ‖b i‖^2
  have o1 := mid_linear (s := s) (o := o) (u := p) hs
  have o2 := mid_linear (s := s) (o := o) (u := q) hs
  have o3 := mid_linear (s := s) (o := o) (u := fun i => p i * q i) hs
  simp only [ho,hq,mul_one,Submonoid.coe_one,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_add] at o1 o2 o3
  have c (i : ι) : ((p i * q i : Uni N) : Matrix N N ℂ) - 1 = a i + b i + a i * b i := by
    simp only [a,b,Submonoid.coe_mul]
    noncomm_ring
  have ab : ‖𝔼 i ∈ s, a i * b i‖ ≤ (α + β)/2 := by
    refine (norm_mean _).trans ((expect_le_expect (g := fun i => ‖a i‖^2/2 + ‖b i‖^2/2)
      fun i _ => ?_).trans_eq ?_)
    · have := norm_mul_le (a i) (b i)
      nlinarith only [this,sq_nonneg (‖a i‖ - ‖b i‖)]
    · rw [expect_add_distrib,← expect_div,← expect_div]
      ring
  have sq3 : 𝔼 i ∈ s, ‖((p i * q i : Uni N) : Matrix N N ℂ) - 1‖^2 ≤ 2*(α + β) := by
    refine (expect_le_expect (g := fun i => 2*‖a i‖^2 + 2*‖b i‖^2) fun i _ => ?_).trans_eq ?_
    · have := norm_mul_sub_one (p i) (q i)
      have k := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith only [k,sq_nonneg (‖a i‖ - ‖b i‖)]
    · rw [expect_add_distrib,← mul_expect,← mul_expect]
      ring
  have e3 : 𝔼 i ∈ s, (((p i * q i : Uni N) : Matrix N N ℂ) - 1) =
      𝔼 i ∈ s, a i + 𝔼 i ∈ s, b i + 𝔼 i ∈ s, a i * b i := by
    rw [expect_congr rfl fun i _ => c i,expect_add_distrib,expect_add_distrib]
  have np : ‖(mid s o p : Matrix N N ℂ) - 1‖ ≤ 𝔼 i ∈ s, ‖a i‖ := by
    have := norm_mid_sub (s := s) (o := o) (u := p)
    rwa [ho,Submonoid.coe_one] at this
  have nq : ‖(mid s o q : Matrix N N ℂ) - 1‖ ≤ 𝔼 i ∈ s, ‖b i‖ := by
    have := norm_mid_sub (s := s) (o := o) (u := q)
    rwa [hq,Submonoid.coe_one] at this
  have pq : ‖((mid s o p : Matrix N N ℂ) - 1) * ((mid s o q : Matrix N N ℂ) - 1)‖ ≤ (α + β)/2 := by
    have x := (norm_mul_le _ _).trans (mul_le_mul np nq (norm_nonneg _)
      (expect_nonneg fun _ _ => norm_nonneg _))
    have y1 := mean_sq (s := s) fun i => ‖a i‖
    have y2 := mean_sq (s := s) fun i => ‖b i‖
    nlinarith only [x,y1,y2,sq_nonneg ((𝔼 i ∈ s, ‖a i‖) - 𝔼 i ∈ s, ‖b i‖)]
  have e : ((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - (mid s o p * mid s o q : Uni N) =
      (((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - 1 -
        𝔼 i ∈ s, (((p i * q i : Uni N) : Matrix N N ℂ) - 1)) -
      ((mid s o p : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i) - ((mid s o q : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, b i) +
      𝔼 i ∈ s, a i * b i - ((mid s o p : Matrix N N ℂ) - 1) * ((mid s o q : Matrix N N ℂ) - 1) := by
    rw [e3,Submonoid.coe_mul]
    noncomm_ring
  rw [e]
  have t1 := norm_sub_le ((((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - 1 -
        𝔼 i ∈ s, (((p i * q i : Uni N) : Matrix N N ℂ) - 1)) -
      ((mid s o p : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i) - ((mid s o q : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, b i) +
      𝔼 i ∈ s, a i * b i) (((mid s o p : Matrix N N ℂ) - 1) * ((mid s o q : Matrix N N ℂ) - 1))
  have t2 := norm_add_le ((((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - 1 -
        𝔼 i ∈ s, (((p i * q i : Uni N) : Matrix N N ℂ) - 1)) -
      ((mid s o p : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i) - ((mid s o q : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, b i))
      (𝔼 i ∈ s, a i * b i)
  have t3 := norm_sub_le ((((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - 1 -
        𝔼 i ∈ s, (((p i * q i : Uni N) : Matrix N N ℂ) - 1)) -
      ((mid s o p : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i)) ((mid s o q : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, b i)
  have t4 := norm_sub_le (((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - 1 -
        𝔼 i ∈ s, (((p i * q i : Uni N) : Matrix N N ℂ) - 1))
      ((mid s o p : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i)
  change _ ≤ 13 * (α + β)
  change _ ≤ 4*α at o1
  change _ ≤ 4*β at o2
  linarith only [t1,t2,t3,t4,o1,o2,o3,sq3,ab,pq]

/-- **The unitary mean of products.** -/
theorem mid_pair (hs : s.Nonempty) :
    ‖((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - (mid s o p * mid s o q : Uni N)‖ ≤
      13 * (𝔼 i ∈ s, ‖(p i : Matrix N N ℂ) - (p o : Matrix N N ℂ)‖^2 +
        𝔼 i ∈ s, ‖(q i : Matrix N N ℂ) - (q o : Matrix N N ℂ)‖^2) := by
  have k := pair_one (s := s) (o := o) (p := fun i => (p o)⁻¹ * p i) (q := fun i => q i * (q o)⁻¹)
    (inv_mul_cancel _) (mul_inv_cancel _) hs
  have e1 : (mid s o fun i => (p o)⁻¹ * p i * (q i * (q o)⁻¹)) =
      (p o)⁻¹ * (mid s o fun i => p i * q i) * (q o)⁻¹ := by
    rw [← mid_mul]
    congr 1
    funext i
    group
  have e2 : (mid s o fun i => (p o)⁻¹ * p i) * (mid s o fun i => q i * (q o)⁻¹) =
      (p o)⁻¹ * (mid s o p * mid s o q) * (q o)⁻¹ := by
    rw [mid_left,mid_right]
    group
  rw [e1,e2] at k
  have d (a b x y : Uni N) : ‖((a * x * b : Uni N) : Matrix N N ℂ) - (a * y * b : Uni N)‖ =
      ‖(x : Matrix N N ℂ) - (y : Matrix N N ℂ)‖ := by
    simp only [Submonoid.coe_mul]
    rw [← Matrix.sub_mul,← Matrix.mul_sub,norm_mul_uni,norm_uni_mul]
  rw [d] at k
  have n1 (i : ι) : ‖(((p o)⁻¹ * p i : Uni N) : Matrix N N ℂ) - 1‖ =
      ‖(p i : Matrix N N ℂ) - (p o : Matrix N N ℂ)‖ := norm_inv_mul_sub _ _
  have n2 (i : ι) : ‖((q i * (q o)⁻¹ : Uni N) : Matrix N N ℂ) - 1‖ =
      ‖(q i : Matrix N N ℂ) - (q o : Matrix N N ℂ)‖ := by
    have := d 1 (q o)⁻¹ (q i) (q o)
    rwa [one_mul,one_mul,mul_inv_cancel,Submonoid.coe_one] at this
  simp only [n1,n2] at k
  exact k

end
end Theory.WilsonMidPair
