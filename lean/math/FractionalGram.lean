import Mathlib
import math.Irreducible

/-!
# Strict negative type from fractional powers of finite Gram matrices

For a positive semidefinite matrix with unit diagonal and off-diagonal
entries in [0,1), the entrywise kernel (1 - t G) ^ α is strictly
conditionally negative for 0 < t, α < 1. The proof uses finite sums and
the mean value theorem. Entrywise powers become diagonally dominant.
This supplies the sign for a high derivative uniformly in t. Descend
one derivative at a time, using the Schur product theorem at t = 0.
-/
namespace Theory.FractionalGram
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped Classical Matrix

variable {I : Type*}

structure Correlation (G : Matrix I I ℝ) : Prop where
  psd : G.PosSemidef
  diag : ∀ i, G i i = 1
  nonneg : ∀ i j, 0 ≤ G i j
  separated : ∀ i j, i ≠ j → G i j < 1

variable {G : Matrix I I ℝ} {α t : ℝ} {n : ℕ}

theorem Correlation.le (h : Correlation G) (i j : I) : G i j ≤ 1 := by
  by_cases e : i = j
  · exact le_of_eq (e ▸ h.diag i)
  exact (h.separated i j e).le

theorem Correlation.base (h : Correlation G) (ht : t ∈ Ico (0:ℝ) 1) (i j : I) :
    0 < 1-t*G i j := by nlinarith [h.le i j,ht.1,ht.2]

variable [Fintype I]

def derivSum (G : Matrix I I ℝ) (c : I → ℝ) (α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, c i*c j*(G i j)^n * (1-t*G i j)^(α-(n:ℝ))

theorem derivSum_rate (h : Correlation G) (c : I → ℝ) (α : ℝ) (n : ℕ)
    (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivAt (derivSum G c α n) (((n:ℝ)-α)*derivSum G c α (n+1) t) t := by
  unfold derivSum
  simp only [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have r : HasDerivAt (fun s : ℝ => 1-s*G i j) (-G i j) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (G i j)).const_sub 1
  apply ((r.rpow_const (p := α-(n:ℝ)) (.inl (h.base ht i j).ne')).const_mul _).congr_deriv
  rw [Nat.cast_add,Nat.cast_one, ← sub_sub, pow_succ]
  ring

omit [Fintype I] in
theorem schur_power (h : G.PosSemidef) (hn : 1 ≤ n) :
    (Matrix.of fun i j => G i j ^ n).PosSemidef := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show (Matrix.of fun i j => G i j ^ 1) = G by ext; simp]
    exact h
  | succ n _ ih =>
    rw [show (Matrix.of fun i j => G i j ^ (n+1)) =
      (Matrix.of fun i j => G i j ^ n) ⊙ G by ext; simp [pow_succ]]
    exact ih.hadamard h

theorem initial (h : G.PosSemidef) (c : I → ℝ) (α : ℝ) (hn : 1 ≤ n) :
    0 ≤ derivSum G c α n 0 := by
  have a := (schur_power h hn).dotProduct_mulVec_nonneg c
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum] at a
  simpa [derivSum,mul_comm,mul_left_comm,mul_assoc] using a

def lower (G : Matrix I I ℝ) (c : I → ℝ) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, if i = j then c i ^ 2 else -|c i*c j| * G i j ^ n

theorem lower_limit (h : Correlation G) (c : I → ℝ) :
    Tendsto (lower G c) atTop (𝓝 (∑ i, c i ^ 2)) := by
  have k (i : I) : (∑ j : I, if i = j then c i ^ 2 else (0:ℝ)) = c i ^ 2 := by simp
  conv => rhs; arg 1; rw [show (∑ i, c i ^ 2) = ∑ i, ∑ j : I,
    if i = j then c i ^ 2 else (0:ℝ) by simp only [k]]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  by_cases e : i = j
  · simpa only [ite_eq_left e] using (tendsto_const_nhds (x := c i^2) (f := atTop (α := ℕ)))
  simp only [ite_eq_right e]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (h.nonneg i j)
    (h.separated i j e)).const_mul (-|c i*c j|)

theorem lower_positive (h : Correlation G) {c : I → ℝ} (hc : c ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 < lower G c n := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
  have s : 0 < ∑ i, c i ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  exact ((eventually_ge_atTop 1).and ((lower_limit h c).eventually (lt_mem_nhds s))).exists

theorem uniform_lower (h : Correlation G) (c : I → ℝ) (ha : α < 1) (hn : 1 ≤ n)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    lower G c n * (1-t)^(α-(n:ℝ)) ≤ derivSum G c α n t := by
  unfold lower derivSum
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases e : i = j
  · subst j
    simp [h.diag,sq]
  rw [ite_eq_right e]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hg := h.nonneg i j
  have p := h.base ⟨ht.1.le,ht.2⟩ i j
  have r := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht.2)
    (show 1-t ≤ 1-t*G i j by nlinarith [h.le i j,ht.1]) (sub_nonpos.mpr (ha.le.trans hn'))
  exact (mul_le_mul_of_nonpos_left r (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (abs_nonneg _)) (pow_nonneg hg n))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg hg n))
        (Real.rpow_nonneg p.le _))

theorem mean (h : Correlation G) (c : I → ℝ) (α : ℝ) (n : ℕ)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ s ∈ Ioo (0:ℝ) 1, ((n:ℝ)-α)*derivSum G c α (n+1) s =
      (derivSum G c α n t - derivSum G c α n 0) / t := by
  have r (s : ℝ) (hs : s ∈ Icc 0 t) :=
    derivSum_rate h c α n (show s ∈ Ico (0:ℝ) 1 from ⟨hs.1,hs.2.trans_lt ht.2⟩)
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope (derivSum G c α n)
    (fun x => ((n:ℝ)-α)*derivSum G c α (n+1) x) ht.1
    (fun x hx => (r x hx).continuousAt.continuousWithinAt) (fun x hx => r x (Ioo_subset_Icc_self hx))
  exact ⟨s,⟨hs.1,hs.2.trans ht.2⟩,by simpa only [sub_zero] using e⟩

theorem first_positive (h : Correlation G) {c : I → ℝ} (hc : c ≠ 0) (ha : α < 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < derivSum G c α 1 t := by
  obtain ⟨N,hN,p⟩ := lower_positive h hc
  suffices ∀ n, n ≤ N → 1 ≤ n → ∀ s ∈ Ioo (0:ℝ) 1, 0 < derivSum G c α n s from
    this 1 hN le_rfl t ht
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    intro _ s hs
    exact lt_of_lt_of_le (mul_pos p (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _))
      (uniform_lower h c ha hN hs)
  | of_succ n _ ih =>
    intro lo x hx
    obtain ⟨s,hs,e⟩ := mean h c α n hx
    have r : α < n := ha.trans_le (by exact_mod_cast lo)
    have d := mul_pos (sub_pos.mpr r) (ih (by omega) s hs)
    rw [e,lt_div_iff₀ hx.1, zero_mul] at d
    exact lt_of_le_of_lt (initial h.psd c α lo) (sub_pos.mp d)

theorem strict (h : Correlation G) {c : I → ℝ} (hc : c ≠ 0) (hz : ∑ i, c i = 0)
    (ha : α ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∑ i, ∑ j, c i*c j*(1-t*G i j)^α) < 0 := by
  obtain ⟨s,hs,e⟩ := mean h c α 0 ht
  have r := first_positive h hc ha.2 hs
  have d := mul_neg_of_neg_of_pos (show ((0:ℕ):ℝ)-α < 0 by simpa using ha.1) r
  have z : derivSum G c α 0 0 = 0 := by simp [derivSum,← Finset.mul_sum,hz]
  rw [e,z,sub_zero,div_lt_iff₀ ht.1,zero_mul] at d
  simpa [derivSum] using d

end
end Theory.FractionalGram
