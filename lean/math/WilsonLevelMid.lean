import math.WilsonLevel
/-!
# The average of unitary matrices in the normalised norms

The average `mid` of unitary matrices is close to the distinguished member (`level_mid_sub`), it is a Lipschitz function of
the members (`level_mid_lip`), and it is the mean value to the first order (`level_mid_linear`). The average of the products
p_i q_i is the product of the averages up to terms of the second order in the distances between the members
(`level_mid_pair`). The squares are taken one level higher. The constants are universal.
-/

set_option autoImplicit false

namespace Theory.WilsonLevel

open Finset Matrix Theory.TraceMatrix Theory.WilsonCayley Theory.WilsonMidPair
open scoped Matrix BigOperators

variable {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] {ι : Type*} {s : Finset ι} {o : ι}
  {u v p q : ι → Uni N} (n : ℕ)

/-- The average is close to the distinguished member if the members are close to it. -/
theorem level_mid_sub : level n ((mid s o u : Matrix N N ℂ) - (u o : Matrix N N ℂ)) ≤
    𝔼 i ∈ s, level n ((u i : Matrix N N ℂ) - (u o : Matrix N N ℂ)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have e : part (0 : Matrix N N ℂ) = 0 := by rw [part,conjTranspose_zero,sub_self,smul_zero]
    have a : cay (0 : Matrix N N ℂ) = 1 := Subtype.ext (by
      rw [cay_val,e,zero_mul,smul_zero,add_zero]
      rfl)
    rw [mid,expect_empty,a,mul_one,sub_self,level_zero,expect_empty]
  rw [← level_inv_mul_sub,mid,inv_mul_cancel_left]
  refine (level_cay_sub_one n _).trans ?_
  have e : (𝔼 i ∈ s, (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ)) - 1 =
      𝔼 i ∈ s, ((((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ) - 1) := by
    rw [expect_sub_distrib,expect_const hs]
  rw [e]
  refine (level_mean n _ _).trans_eq (expect_congr rfl fun i _ => ?_)
  exact level_inv_mul_sub n _ _

/-- **To first order the average is the mean value.** -/
theorem level_mid_linear (hs : s.Nonempty) :
    level n ((mid s o u : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, ((u i : Matrix N N ℂ) - 1)) ≤
      4 * (level (n+1) ((u o : Matrix N N ℂ) - 1)^2 + 𝔼 i ∈ s, level (n+1) ((u i : Matrix N N ℂ) - 1)^2) := by
  let a (i : ι) : Matrix N N ℂ := (u i : Matrix N N ℂ) - 1
  let b : Matrix N N ℂ := (u o : Matrix N N ℂ) - 1
  let M : Matrix N N ℂ := 𝔼 i ∈ s, (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ)
  let x := level (n+1) b
  let y := 𝔼 i ∈ s, level (n+1) (a i)
  let z := 𝔼 i ∈ s, level (n+1) (a i)^2
  have x0 : 0 ≤ x := level_nonneg _ _
  have y0 : 0 ≤ y := expect_nonneg fun _ _ => level_nonneg _ _
  have yz : y^2 ≤ z := mean_sq (s := s) fun i => level (n+1) (a i)
  have unit (v : Uni N) : ((v : Matrix N N ℂ) - 1)ᴴ = -((v : Matrix N N ℂ) - 1) -
      ((v : Matrix N N ℂ) - 1)ᴴ * ((v : Matrix N N ℂ) - 1) := by
    have k := star_mul_coe v
    have e : ((v : Matrix N N ℂ) - 1)ᴴ * ((v : Matrix N N ℂ) - 1) =
        (v : Matrix N N ℂ)ᴴ * (v : Matrix N N ℂ) - (v : Matrix N N ℂ)ᴴ - (v : Matrix N N ℂ) + 1 := by
      rw [conjTranspose_sub,conjTranspose_one]
      noncomm_ring
    rw [e,k,conjTranspose_sub,conjTranspose_one]
    abel
  have m1 : level (n+1) (M - 1) ≤ x + y := by
    have e : M - 1 = 𝔼 i ∈ s, ((((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ) - 1) := by
      rw [expect_sub_distrib,expect_const hs]
    rw [e]
    refine (level_mean _ _ _).trans ?_
    have k : ∀ i ∈ s, level (n+1) ((((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ) - 1) ≤ x + level (n+1) (a i) :=
      fun i _ => by
        rw [level_inv_mul_sub]
        have e : (u i : Matrix N N ℂ) - (u o : Matrix N N ℂ) = a i - b := (sub_sub_sub_cancel_right _ _ _).symm
        rw [e]
        exact (level_sub (n+1) (a i) b).trans_eq (add_comm _ _)
    refine (expect_le_expect k).trans_eq ?_
    rw [expect_add_distrib,expect_const hs]
  have p1 : level n ((2:ℝ) • part M - (𝔼 i ∈ s, a i - b)) ≤ x^2 + z := by
    have e : (2:ℝ) • part M - (𝔼 i ∈ s, a i - b) = 𝔼 i ∈ s,
        (1/2 : ℝ) • ((a i)ᴴ * a i - bᴴ * b + (bᴴ * a i - (a i)ᴴ * b)) := by
      have l : (2:ℝ) • part M = 𝔼 i ∈ s, (1/2 : ℝ) •
          ((((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ) - (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ)ᴴ) := by
        rw [← smul_expect,expect_sub_distrib,← star_expect,part,smul_smul]
        norm_num
        rfl
      have r : 𝔼 i ∈ s, a i - b = 𝔼 i ∈ s, (a i - b) := by
        rw [expect_sub_distrib s a fun _ => b,expect_const hs]
      rw [l,r,← expect_sub_distrib]
      refine expect_congr rfl fun i _ => ?_
      have k1 : (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ) = (1 + bᴴ) * (1 + a i) := by
        rw [Submonoid.coe_mul,WilsonCayley.coe_inv]
        change _ = (1 + ((u o : Matrix N N ℂ) - 1)ᴴ) * (1 + ((u i : Matrix N N ℂ) - 1))
        rw [conjTranspose_sub,conjTranspose_one,add_sub_cancel,add_sub_cancel]
      have k2 : (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ)ᴴ = (1 + (a i)ᴴ) * (1 + b) := by
        rw [k1,conjTranspose_mul,conjTranspose_add,conjTranspose_add,conjTranspose_one,
          conjTranspose_conjTranspose]
      have h1 : bᴴ = -b - bᴴ * b := unit (u o)
      have h2 : (a i)ᴴ = -a i - (a i)ᴴ * a i := unit (u i)
      rw [k2,k1]
      have t1 : (1 + bᴴ) * (1 + a i) - (1 + (a i)ᴴ) * (1 + b) =
          bᴴ - b + (a i - (a i)ᴴ) + (bᴴ * a i - (a i)ᴴ * b) := by noncomm_ring
      have t2 : bᴴ - b = -(2:ℝ) • b - bᴴ * b := by
        refine (congrArg (· - b) h1).trans ?_
        rw [neg_smul,two_smul]
        abel
      have t3 : a i - (a i)ᴴ = (2:ℝ) • a i + (a i)ᴴ * a i := by
        refine (congrArg (a i - ·) h2).trans ?_
        rw [two_smul]
        abel
      rw [t1,t2,t3]
      module
    rw [e]
    refine (level_mean _ _ _).trans ?_
    have k : ∀ i ∈ s, level n ((1/2 : ℝ) • ((a i)ᴴ * a i - bᴴ * b + (bᴴ * a i - (a i)ᴴ * b))) ≤
        x^2 + level (n+1) (a i)^2 := fun i _ => by
      have n1 := level_mul n (a i)ᴴ (a i)
      have n2 := level_mul n bᴴ b
      have n3 := level_mul n bᴴ (a i)
      have n4 := level_mul n (a i)ᴴ b
      rw [level_star] at n1 n2 n3 n4
      have q := (level_add n ((a i)ᴴ * a i - bᴴ * b) (bᴴ * a i - (a i)ᴴ * b)).trans
        (add_le_add (level_sub _ _ _) (level_sub _ _ _))
      have r := level_smul n ((a i)ᴴ * a i - bᴴ * b + (bᴴ * a i - (a i)ᴴ * b)) (1/2)
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at r
      change _ ≤ level (n+1) b^2 + level (n+1) (a i)^2
      nlinarith only [n1,n2,n3,n4,q,r,sq_nonneg (level (n+1) b - level (n+1) (a i))]
    refine (expect_le_expect k).trans_eq ?_
    rw [expect_add_distrib,expect_const hs]
  have p2 := level_cay_linear n M
  have p3 := level_cay_sub_one (n+1) M
  have e : (mid s o u : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i =
      ((2:ℝ) • part M - (𝔼 i ∈ s, a i - b)) + ((cay M : Matrix N N ℂ) - 1 - (2:ℝ) • part M) +
        b * ((cay M : Matrix N N ℂ) - 1) := by
    have k : (mid s o u : Matrix N N ℂ) = (1 + b) * (cay M : Matrix N N ℂ) := by
      change _ = (1 + ((u o : Matrix N N ℂ) - 1)) * _
      rw [add_sub_cancel]
      rfl
    rw [k]
    noncomm_ring
  change level n ((mid s o u : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i) ≤ 4 * (x^2 + z)
  rw [e]
  have q := (level_add n ((2:ℝ) • part M - (𝔼 i ∈ s, a i - b) +
    ((cay M : Matrix N N ℂ) - 1 - (2:ℝ) • part M)) (b * ((cay M : Matrix N N ℂ) - 1))).trans
      (add_le_add (level_add _ _ _) (level_mul_le b _ (le_refl x) (p3.trans m1)))
  have m2 : level (n+1) (M - 1)^2 ≤ (x+y)^2 := pow_le_pow_left₀ (level_nonneg _ _) m1 2
  nlinarith only [q,p1,p2,m2,yz,x0,y0,sq_nonneg (x-y)]

/-- **The unitary mean is Lipschitz.** -/
theorem level_mid_lip (hs : s.Nonempty) : level n ((mid s o u : Matrix N N ℂ) - (mid s o v : Matrix N N ℂ)) ≤
    2 * level n ((u o : Matrix N N ℂ) - (v o : Matrix N N ℂ)) +
      𝔼 i ∈ s, level n ((u i : Matrix N N ℂ) - (v i : Matrix N N ℂ)) := by
  have a := level_mul_sub_mul n (u o) (cay (𝔼 i ∈ s, (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ))) (v o)
    (cay (𝔼 i ∈ s, (((v o)⁻¹ * v i : Uni N) : Matrix N N ℂ)))
  have b := level_cay_lip n (𝔼 i ∈ s, (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ))
    (𝔼 i ∈ s, (((v o)⁻¹ * v i : Uni N) : Matrix N N ℂ))
  rw [← expect_sub_distrib] at b
  have c := (level_mean n s fun i => (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ) -
    (((v o)⁻¹ * v i : Uni N) : Matrix N N ℂ)).trans
      (expect_le_expect fun i _ => level_quot_sub n (u o) (u i) (v o) (v i))
  rw [expect_add_distrib,expect_const hs] at c
  rw [mid,mid]
  linarith only [a,b,c]

theorem level_pair_one (ho : p o = 1) (hq : q o = 1) (hs : s.Nonempty) :
    level n (((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - ((mid s o p * mid s o q : Uni N) : Matrix N N ℂ)) ≤
      13 * (𝔼 i ∈ s, level (n+1) ((p i : Matrix N N ℂ) - 1)^2 +
        𝔼 i ∈ s, level (n+1) ((q i : Matrix N N ℂ) - 1)^2) := by
  let a (i : ι) : Matrix N N ℂ := (p i : Matrix N N ℂ) - 1
  let b (i : ι) : Matrix N N ℂ := (q i : Matrix N N ℂ) - 1
  let α : ℝ := 𝔼 i ∈ s, level (n+1) (a i)^2
  let β : ℝ := 𝔼 i ∈ s, level (n+1) (b i)^2
  have o1 := level_mid_linear (s := s) (o := o) (u := p) n hs
  have o2 := level_mid_linear (s := s) (o := o) (u := q) n hs
  have o3 := level_mid_linear (s := s) (o := o) (u := fun i => p i * q i) n hs
  simp only [ho,hq,mul_one,Submonoid.coe_one,sub_self,level_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_add] at o1 o2 o3
  have c (i : ι) : ((p i * q i : Uni N) : Matrix N N ℂ) - 1 = a i + b i + a i * b i := by
    simp only [a,b,Submonoid.coe_mul]
    noncomm_ring
  have ab : level n (𝔼 i ∈ s, a i * b i) ≤ (α + β)/2 := by
    refine (level_mean _ _ _).trans ((expect_le_expect
      (g := fun i => level (n+1) (a i)^2/2 + level (n+1) (b i)^2/2) fun i _ => ?_).trans_eq ?_)
    · have := level_mul n (a i) (b i)
      nlinarith only [this,sq_nonneg (level (n+1) (a i) - level (n+1) (b i))]
    · rw [expect_add_distrib,← expect_div,← expect_div]
      ring
  have sq3 : 𝔼 i ∈ s, level (n+1) (((p i * q i : Uni N) : Matrix N N ℂ) - 1)^2 ≤ 2*(α + β) := by
    refine (expect_le_expect (g := fun i => 2*level (n+1) (a i)^2 + 2*level (n+1) (b i)^2)
      fun i _ => ?_).trans_eq ?_
    · have := level_mul_sub_one (n+1) (p i) (q i)
      have k := pow_le_pow_left₀ (level_nonneg _ _) this 2
      nlinarith only [k,sq_nonneg (level (n+1) (a i) - level (n+1) (b i))]
    · rw [expect_add_distrib,← mul_expect,← mul_expect]
      ring
  have e3 : 𝔼 i ∈ s, (((p i * q i : Uni N) : Matrix N N ℂ) - 1) =
      𝔼 i ∈ s, a i + 𝔼 i ∈ s, b i + 𝔼 i ∈ s, a i * b i := by
    rw [expect_congr rfl fun i _ => c i,expect_add_distrib,expect_add_distrib]
  have np : level (n+1) ((mid s o p : Matrix N N ℂ) - 1) ≤ 𝔼 i ∈ s, level (n+1) (a i) := by
    have := level_mid_sub (s := s) (o := o) (u := p) (n+1)
    rwa [ho,Submonoid.coe_one] at this
  have nq : level (n+1) ((mid s o q : Matrix N N ℂ) - 1) ≤ 𝔼 i ∈ s, level (n+1) (b i) := by
    have := level_mid_sub (s := s) (o := o) (u := q) (n+1)
    rwa [hq,Submonoid.coe_one] at this
  have pq : level n (((mid s o p : Matrix N N ℂ) - 1) * ((mid s o q : Matrix N N ℂ) - 1)) ≤ (α + β)/2 := by
    have x := level_mul_le _ _ np nq
    have y1 := mean_sq (s := s) fun i => level (n+1) (a i)
    have y2 := mean_sq (s := s) fun i => level (n+1) (b i)
    nlinarith only [x,y1,y2,sq_nonneg ((𝔼 i ∈ s, level (n+1) (a i)) - 𝔼 i ∈ s, level (n+1) (b i))]
  have e : ((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - ((mid s o p * mid s o q : Uni N) : Matrix N N ℂ) =
      (((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - 1 -
        𝔼 i ∈ s, (((p i * q i : Uni N) : Matrix N N ℂ) - 1)) -
      ((mid s o p : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i) - ((mid s o q : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, b i) +
      𝔼 i ∈ s, a i * b i - ((mid s o p : Matrix N N ℂ) - 1) * ((mid s o q : Matrix N N ℂ) - 1) := by
    rw [e3,Submonoid.coe_mul]
    noncomm_ring
  rw [e]
  have t1 := level_sub n ((((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - 1 -
        𝔼 i ∈ s, (((p i * q i : Uni N) : Matrix N N ℂ) - 1)) -
      ((mid s o p : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i) - ((mid s o q : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, b i) +
      𝔼 i ∈ s, a i * b i) (((mid s o p : Matrix N N ℂ) - 1) * ((mid s o q : Matrix N N ℂ) - 1))
  have t2 := level_add n ((((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - 1 -
        𝔼 i ∈ s, (((p i * q i : Uni N) : Matrix N N ℂ) - 1)) -
      ((mid s o p : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i) - ((mid s o q : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, b i))
      (𝔼 i ∈ s, a i * b i)
  have t3 := level_sub n ((((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - 1 -
        𝔼 i ∈ s, (((p i * q i : Uni N) : Matrix N N ℂ) - 1)) -
      ((mid s o p : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i)) ((mid s o q : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, b i)
  have t4 := level_sub n (((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - 1 -
        𝔼 i ∈ s, (((p i * q i : Uni N) : Matrix N N ℂ) - 1))
      ((mid s o p : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i)
  change _ ≤ 13 * (α + β)
  change _ ≤ 4*α at o1
  change _ ≤ 4*β at o2
  linarith only [t1,t2,t3,t4,o1,o2,o3,sq3,ab,pq]

/-- **The unitary mean of products.** -/
theorem level_mid_pair (hs : s.Nonempty) :
    level n (((mid s o fun i => p i * q i : Uni N) : Matrix N N ℂ) - ((mid s o p * mid s o q : Uni N) : Matrix N N ℂ)) ≤
      13 * (𝔼 i ∈ s, level (n+1) ((p i : Matrix N N ℂ) - (p o : Matrix N N ℂ))^2 +
        𝔼 i ∈ s, level (n+1) ((q i : Matrix N N ℂ) - (q o : Matrix N N ℂ))^2) := by
  have k := level_pair_one (s := s) (o := o) (p := fun i => (p o)⁻¹ * p i) (q := fun i => q i * (q o)⁻¹) n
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
  rw [e1,e2,level_sides] at k
  simp only [level_inv_mul_sub,level_mul_inv_sub] at k
  exact k

end Theory.WilsonLevel
