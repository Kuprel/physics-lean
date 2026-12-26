import math.BMNModesFields

/-!
# Normalized symmetric pairs, including a double zero mode
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Real Finset

abbrev Tensor := ℤ → ℤ → ℝ

def shell (M : ℕ) : Band := Icc (-(M:ℤ)) M

def multiplicity (n : ℕ) : ℝ := if n = 0 then 2 else 1

def size (n : ℕ) := √(2*multiplicity n)

theorem multiplicity_pos (n : ℕ) : 0 < multiplicity n := by
  unfold multiplicity
  split <;> norm_num

theorem size_pos (n : ℕ) : 0 < size n :=
  sqrt_pos.mpr (mul_pos (by norm_num) (multiplicity_pos n))

theorem size_sq (n : ℕ) : size n ^ 2 = 2*multiplicity n :=
  sq_sqrt (mul_pos (by norm_num) (multiplicity_pos n)).le

def spike (k l : ℤ) : Tensor :=
  fun i j => if i = k then (if j = l then 1 else 0) else 0

def pair (n : ℕ) : Tensor := fun i j =>
  (spike n (-(n:ℤ)) i j + spike (-(n:ℤ)) n i j)/size n

theorem pair_symm (n : ℕ) (i j : ℤ) : pair n i j = pair n j i := by
  have a (k l : ℤ) : spike k l i j = spike l k j i := by
    unfold spike
    split_ifs <;> simp_all
  rw [pair,pair,a,a,add_comm]

theorem pair_weight (n : ℕ) : pair n n (-(n:ℤ)) = multiplicity n/size n := by
  by_cases h : n = 0
  · subst n
    norm_num [pair,spike,multiplicity]
  have a : (n:ℤ) ≠ -(n:ℤ) := by omega
  simp [pair,spike,multiplicity,a,h]

theorem pair_other {m n : ℕ} (h : m ≠ n) : pair n m (-(m:ℤ)) = 0 := by
  have a : (m:ℤ) ≠ (n:ℤ) := by omega
  have b : (m:ℤ) ≠ -(n:ℤ) := by omega
  simp [pair,spike,a,b]

theorem pair_sum {n M : ℕ} (hn : n ≤ M) (F : Tensor) :
    (∑ i ∈ shell M, ∑ j ∈ shell M, pair n i j * F i j) =
      (F n (-(n:ℤ)) + F (-(n:ℤ)) n)/size n := by
  have a : (n:ℤ) ∈ shell M := by simp [shell]; omega
  have b : -(n:ℤ) ∈ shell M := by simp [shell]; omega
  have e (k l : ℤ) (hk : k ∈ shell M) (hl : l ∈ shell M) :
      (∑ i ∈ shell M, ∑ j ∈ shell M, spike k l i j * F i j) = F k l := by
    simp_rw [spike,ite_mul,zero_mul,one_mul,Finset.sum_ite_irrel]
    simp [hk,hl]
  simp only [pair,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
  rw [e _ _ a b,e _ _ b a]

def dot (M : ℕ) (X Y : Tensor) := ∑ i ∈ shell M, ∑ j ∈ shell M, X i j * Y i j

theorem orthonormal {m M : ℕ} (hm : m ≤ M) (n : ℕ) :
    dot M (pair m) (pair n) = if m = n then 1 else 0 := by
  rw [dot,pair_sum hm,pair_symm n (-(m:ℤ))]
  by_cases h : m = n
  · subst m
    rw [ite_eq_left rfl,pair_weight]
    have a := size_pos n
    field_simp
    linarith [size_sq n]
  rw [ite_eq_right h,pair_other h]
  simp


theorem pair_zero {i j : ℤ} (h : i+j ≠ 0) (n : ℕ) : pair n i j = 0 := by
  have e (k : ℤ) : spike k (-k) i j = 0 := by
    unfold spike
    split_ifs <;> first | rfl | omega
  rw [pair,e,show spike (-(n:ℤ)) n i j = 0 by simpa using e (-(n:ℤ)),zero_add,zero_div]

theorem complete {X : Tensor} (hs : ∀ i j, X i j = X j i)
    (hz : ∀ i j, i+j ≠ 0 → X i j = 0) (M : ℕ) (i j : ℤ)
    (hi : i ∈ shell M) :
    X i j = ∑ m ∈ range (M+1), dot M (pair m) X * pair m i j := by
  by_cases h : i+j = 0
  · let n := i.natAbs
    have hn : n ≤ M := by simp only [shell,mem_Icc] at hi; unfold n; omega
    have e : X i j = X n (-(n:ℤ)) ∧ ∀ m, pair m i j = pair m n (-(n:ℤ)) := by
      rcases (show i = (n:ℤ) ∧ j = -(n:ℤ) ∨ i = -(n:ℤ) ∧ j = (n:ℤ) by unfold n; omega) with
        ⟨a,b⟩|⟨a,b⟩
      · rw [a,b]
        exact ⟨rfl,fun _ => rfl⟩
      rw [a,b]
      exact ⟨hs _ _,fun m => pair_symm m _ _⟩
    simp_rw [e.1,e.2]
    rw [sum_eq_single_of_mem n (mem_range.mpr (by omega)),dot,pair_sum hn,
      hs (-(n:ℤ)),pair_weight]
    · have z := size_pos n
      field_simp
      linear_combination X n (-(n:ℤ)) * size_sq n
    · intro m _ hm
      rw [pair_other (Ne.symm hm),mul_zero]
  rw [hz i j h]
  simp [pair_zero h]

end
end Theory.PlaneWave.Modes
