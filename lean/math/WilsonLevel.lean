import math.TraceMatrix
import math.WilsonMidPair
import math.WilsonSize
/-!
# Unitary matrices and their averages in the normalised norms

`level n` is the norm (tr (A*A)^(p/2))^(1/p) of a matrix with p = 2^(n+1), where tr is the normalised trace. Here are its
properties for unitary matrices and for the average `mid`: the average is a Lipschitz function of the members
(`level_mid_lip`), it is the mean value to the first order (`level_mid_linear`), and the average of products is the product
of the averages up to terms of the second order (`level_mid_pair`). A square costs one level. No constant depends on the
size of the matrices.

`Fine.of_small` and `Fine.small` connect the norms of matrix functions with the norms of their values.
-/

set_option autoImplicit false

namespace Theory.WilsonLevel

open Finset MeasureTheory Theory.TraceMatrix Theory.WilsonCayley Theory.WilsonMidPair Theory.WilsonSize
open scoped Matrix BigOperators

section
variable {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]

/-! ## The norms of single matrices -/

section
variable (n : ℕ) (A B : Matrix N N ℂ)

theorem level_zero : level n (0 : Matrix N N ℂ) = 0 :=
  le_antisymm (fine_level.mp Fine.zero) (level_nonneg n _)

theorem level_one_le : level n (1 : Matrix N N ℂ) ≤ 1 := fine_level.mp Fine.one

theorem level_add : level n (A + B) ≤ level n A + level n B :=
  fine_level.mp ((fine_level.mpr le_rfl).add (fine_level.mpr le_rfl))

theorem level_neg : level n (-A) = level n A :=
  le_antisymm (fine_level.mp (fine_level.mpr le_rfl).neg)
    (by simpa using fine_level.mp (fine_level.mpr (le_refl (level n (-A)))).neg)

theorem level_sub : level n (A - B) ≤ level n A + level n B :=
  fine_level.mp ((fine_level.mpr le_rfl).sub (fine_level.mpr le_rfl))

theorem level_sub_rev : level n (A - B) = level n (B - A) := by
  rw [← level_neg n (A - B),neg_sub]

/-- The triangle inequality for distances. -/
theorem level_tri (C : Matrix N N ℂ) : level n (A - C) ≤ level n (A - B) + level n (B - C) := by
  have h := level_add n (A - B) (B - C)
  rwa [sub_add_sub_cancel] at h

theorem level_star : level n Aᴴ = level n A :=
  le_antisymm (fine_level.mp (fine_level.mpr le_rfl).star)
    (by simpa using fine_level.mp (fine_level.mpr (le_refl (level n Aᴴ))).star)

theorem level_smul (c : ℝ) : level n (c • A) ≤ |c| * level n A :=
  fine_level.mp ((fine_level.mpr le_rfl).smul c)

variable {n} in
theorem level_mono {m : ℕ} (h : m ≤ n) : level m A ≤ level n A :=
  fine_level.mp ((fine_level.mpr le_rfl).lower h)

theorem level_succ : level n A ≤ level (n+1) A := level_mono A n.le_succ

/-- **Hoelder's inequality.** A product costs one level. -/
theorem level_mul : level n (A * B) ≤ level (n+1) A * level (n+1) B :=
  fine_level.mp ((fine_level.mpr le_rfl).mul (fine_level.mpr le_rfl))

variable {n} in
theorem level_mul_le {a b : ℝ} (ha : level (n+1) A ≤ a) (hb : level (n+1) B ≤ b) : level n (A * B) ≤ a * b :=
  (level_mul n A B).trans (mul_le_mul ha hb (level_nonneg _ _) ((level_nonneg _ _).trans ha))

/-- Factors with bounded operator norm cost nothing. -/
theorem level_top_mul {K : ℝ} (hK : top A ≤ K) : level n (A * B) ≤ K * level n B :=
  fine_level.mp ((fine_level.mpr le_rfl).top_left continuous_const ((top_nonneg A).trans hK) fun _ => hK)

theorem level_mul_top {K : ℝ} (hK : top B ≤ K) : level n (A * B) ≤ level n A * K :=
  fine_level.mp ((fine_level.mpr le_rfl).top_right continuous_const ((top_nonneg B).trans hK) fun _ => hK)

theorem level_le_top : level n A ≤ top A :=
  fine_level.mp (Fine.bounded continuous_const (top_nonneg A) fun _ => le_rfl)

theorem level_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix N N ℂ) :
    level n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, level n (f i) :=
  fine_level.mp (Fine.sum fun _ _ => fine_level.mpr le_rfl)

theorem level_mean {ι : Type*} (s : Finset ι) (f : ι → Matrix N N ℂ) :
    level n (𝔼 i ∈ s, f i) ≤ 𝔼 i ∈ s, level n (f i) :=
  fine_level.mp (Fine.expect fun _ _ => fine_level.mpr le_rfl)

end

/-! ## Unitary matrices -/

section
variable (n : ℕ) (u v : Uni N) (A : Matrix N N ℂ)

omit [Nonempty N] in
theorem top_unitary : top (u : Matrix N N ℂ) ≤ 1 := top_uni (star_mul_coe u)

theorem level_uni_le : level n (u : Matrix N N ℂ) ≤ 1 := (level_le_top n _).trans (top_unitary u)

theorem level_uni_mul : level n ((u : Matrix N N ℂ) * A) = level n A := by
  refine le_antisymm (by simpa using level_top_mul n _ A (top_unitary u)) ?_
  have h := level_top_mul n ((u⁻¹ : Uni N) : Matrix N N ℂ) ((u : Matrix N N ℂ) * A) (top_unitary u⁻¹)
  rwa [WilsonCayley.coe_inv,← Matrix.mul_assoc,star_mul_coe,Matrix.one_mul,one_mul] at h

theorem level_mul_uni : level n (A * (u : Matrix N N ℂ)) = level n A := by
  refine le_antisymm (by simpa using level_mul_top n A _ (top_unitary u)) ?_
  have h := level_mul_top n (A * (u : Matrix N N ℂ)) ((u⁻¹ : Uni N) : Matrix N N ℂ) (top_unitary u⁻¹)
  rwa [WilsonCayley.coe_inv,Matrix.mul_assoc,coe_mul_star,Matrix.mul_one,mul_one] at h

theorem level_star_mul : level n ((u : Matrix N N ℂ)ᴴ * A) = level n A := level_uni_mul n u⁻¹ A

theorem level_mul_star : level n (A * (u : Matrix N N ℂ)ᴴ) = level n A := level_mul_uni n u⁻¹ A

/-- Two unitary matrices are multiplied by unitary matrices from both sides. -/
theorem level_sides (a b : Uni N) :
    level n (((a * u * b : Uni N) : Matrix N N ℂ) - ((a * v * b : Uni N) : Matrix N N ℂ)) = level n ((u : Matrix N N ℂ) - (v : Matrix N N ℂ)) := by
  simp only [Submonoid.coe_mul]
  rw [← Matrix.sub_mul,← Matrix.mul_sub,level_mul_uni,level_uni_mul]

theorem level_left (a : Uni N) :
    level n (((a * u : Uni N) : Matrix N N ℂ) - ((a * v : Uni N) : Matrix N N ℂ)) = level n ((u : Matrix N N ℂ) - (v : Matrix N N ℂ)) := by
  simpa using level_sides n u v a 1

theorem level_right (b : Uni N) :
    level n (((u * b : Uni N) : Matrix N N ℂ) - ((v * b : Uni N) : Matrix N N ℂ)) = level n ((u : Matrix N N ℂ) - (v : Matrix N N ℂ)) := by
  simpa using level_sides n u v 1 b

/-- The distance of u⁻¹ v from the identity. -/
theorem level_inv_mul_sub : level n (((u⁻¹ * v : Uni N) : Matrix N N ℂ) - 1) = level n ((v : Matrix N N ℂ) - (u : Matrix N N ℂ)) := by
  have h := level_left n v u u⁻¹
  rwa [inv_mul_cancel,Submonoid.coe_one] at h

theorem level_mul_inv_sub : level n (((u * v⁻¹ : Uni N) : Matrix N N ℂ) - 1) = level n ((u : Matrix N N ℂ) - (v : Matrix N N ℂ)) := by
  have h := level_right n u v v⁻¹
  rwa [mul_inv_cancel,Submonoid.coe_one] at h

theorem level_inv_sub_inv : level n (((u⁻¹ : Uni N) : Matrix N N ℂ) - ((v⁻¹ : Uni N) : Matrix N N ℂ)) = level n ((u : Matrix N N ℂ) - (v : Matrix N N ℂ)) := by
  rw [WilsonCayley.coe_inv,WilsonCayley.coe_inv,← Matrix.conjTranspose_sub,level_star]

theorem level_inv_sub_one : level n (((u⁻¹ : Uni N) : Matrix N N ℂ) - 1) = level n ((u : Matrix N N ℂ) - (1 : Matrix N N ℂ)) := by
  have h := level_inv_sub_inv n u 1
  rwa [inv_one,Submonoid.coe_one] at h

theorem level_mul_sub_mul (u' v' : Uni N) : level n (((u * v : Uni N) : Matrix N N ℂ) - ((u' * v' : Uni N) : Matrix N N ℂ)) ≤
    level n ((u : Matrix N N ℂ) - (u' : Matrix N N ℂ)) + level n ((v : Matrix N N ℂ) - (v' : Matrix N N ℂ)) := by
  have h := level_tri n ((u * v : Uni N) : Matrix N N ℂ) ((u' * v : Uni N) : Matrix N N ℂ) ((u' * v' : Uni N) : Matrix N N ℂ)
  rwa [level_right,level_left] at h

theorem level_mul_sub_one : level n (((u * v : Uni N) : Matrix N N ℂ) - 1) ≤
    level n ((u : Matrix N N ℂ) - (1 : Matrix N N ℂ)) + level n ((v : Matrix N N ℂ) - (1 : Matrix N N ℂ)) := by
  have h := level_mul_sub_mul n u v 1 1
  rwa [mul_one,Submonoid.coe_one] at h

theorem level_conj_sub_one : level n (((v * u * v⁻¹ : Uni N) : Matrix N N ℂ) - 1) = level n ((u : Matrix N N ℂ) - (1 : Matrix N N ℂ)) := by
  have h := level_sides n u 1 v v⁻¹
  rwa [mul_one,mul_inv_cancel,Submonoid.coe_one] at h

theorem level_quot_sub (a b c d : Uni N) : level n (((a⁻¹ * b : Uni N) : Matrix N N ℂ) - ((c⁻¹ * d : Uni N) : Matrix N N ℂ)) ≤
    level n ((a : Matrix N N ℂ) - (c : Matrix N N ℂ)) + level n ((b : Matrix N N ℂ) - (d : Matrix N N ℂ)) := by
  have h := level_mul_sub_mul n a⁻¹ b c⁻¹ d
  rwa [level_inv_sub_inv] at h

/-- The distance of two unitary matrices is at most 2. -/
theorem level_sub_le_two : level n ((u : Matrix N N ℂ) - (v : Matrix N N ℂ)) ≤ 2 := by
  have h := level_sub n (u : Matrix N N ℂ) (v : Matrix N N ℂ)
  linarith only [h,level_uni_le n u,level_uni_le n v]

end

/-! ## The Cayley transform -/

section
variable (n : ℕ) (M M' : Matrix N N ℂ)

theorem level_part : level n (part M) ≤ level n M / 2 := by
  have h := (level_smul n (M - Mᴴ) (1/4)).trans (mul_le_mul_of_nonneg_left (level_sub n M Mᴴ) (abs_nonneg _))
  rw [level_star,abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at h
  change level n ((1/4 : ℝ) • (M - Mᴴ)) ≤ _
  linarith only [h]

omit [Nonempty N] in
/-- The resolvent of a skew matrix is a contraction. -/
theorem top_res : top (1 - part M)⁻¹ ≤ 1 := by
  have e : (1 - part M)⁻¹ = (1/2 : ℝ) • ((cay M : Matrix N N ℂ) + ((1 : Uni N) : Matrix N N ℂ)) := by
    rw [WilsonMidPair.cay_res,Submonoid.coe_one,sub_add_cancel,smul_smul]
    norm_num
  rw [e,top_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have h := top_add (cay M : Matrix N N ℂ) ((1 : Uni N) : Matrix N N ℂ)
  have a := top_uni (star_mul_coe (cay M))
  have b := top_uni (star_mul_coe (1 : Uni N))
  linarith only [h,a,b]

theorem level_res_mul (A : Matrix N N ℂ) : level n ((1 - part M)⁻¹ * A) ≤ level n A := by
  simpa using level_top_mul n _ A (top_res M)

theorem level_mul_res (A : Matrix N N ℂ) : level n (A * (1 - part M)⁻¹) ≤ level n A := by
  simpa using level_mul_top n A _ (top_res M)

theorem level_cay_sub_one : level n ((cay M : Matrix N N ℂ) - 1) ≤ level n (M - 1) := by
  rw [cay_val,add_sub_cancel_left]
  have h := (level_smul n (part M * (1 - part M)⁻¹) 2).trans
    (mul_le_mul_of_nonneg_left (level_mul_res n M (part M)) (abs_nonneg _))
  have k := level_part n (M - 1)
  rw [part_sub_one] at k
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith only [h,k]

/-- The Cayley transform is Lipschitz. -/
theorem level_cay_lip : level n ((cay M : Matrix N N ℂ) - (cay M' : Matrix N N ℂ)) ≤ level n (M - M') := by
  have h := part_skew M
  have h' := part_skew M'
  have e : (1 - part M)⁻¹ - (1 - part M')⁻¹ = (1 - part M)⁻¹ * (part (M - M') * (1 - part M')⁻¹) := by
    have r := res_right h
    have l := res_left h'
    have s : part (M - M') = (1 - part M') - (1 - part M) := by rw [← WilsonMidPair.part_sub]; abel
    rw [s,sub_mul,mul_sub,l,Matrix.mul_one,← Matrix.mul_assoc _ (1 - part M),r,Matrix.one_mul]
  rw [WilsonMidPair.cay_res,WilsonMidPair.cay_res,sub_sub_sub_cancel_right,← smul_sub,e]
  have a := (level_res_mul n M (part (M - M') * (1 - part M')⁻¹)).trans (level_mul_res n M' _)
  have b := (level_smul n ((1 - part M)⁻¹ * (part (M - M') * (1 - part M')⁻¹)) 2).trans
    (mul_le_mul_of_nonneg_left a (abs_nonneg _))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at b
  linarith only [b,level_part n (M - M')]

/-- The Cayley transform is 1 + (M-M*)/2 up to a square. -/
theorem level_cay_linear : level n ((cay M : Matrix N N ℂ) - 1 - (2:ℝ) • part M) ≤ level (n+1) (M - 1)^2 / 2 := by
  have a := res_left (part_skew M)
  rw [sub_mul,one_mul,sub_eq_iff_eq_add] at a
  have e : (cay M : Matrix N N ℂ) - 1 - (2:ℝ) • part M = (2:ℝ) • (part M * part M * (1 - part M)⁻¹) := by
    rw [cay_val,add_sub_cancel_left,← smul_sub]
    congr 1
    have b : part M * (1 - part M)⁻¹ = (1 - part M)⁻¹ - 1 := by
      rw [eq_sub_iff_add_eq,add_comm]
      exact a.symm
    rw [Matrix.mul_assoc,b,mul_sub,b,Matrix.mul_one]
  have k := level_part (n+1) (M - 1)
  rw [part_sub_one] at k
  have s := level_mul_le (part M) (part M) k k
  have h := (level_smul n (part M * part M * (1 - part M)⁻¹) 2).trans
    (mul_le_mul_of_nonneg_left ((level_mul_res n M _).trans s) (abs_nonneg _))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  rw [e]
  linarith only [h]

end
end
end Theory.WilsonLevel
