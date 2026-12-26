import math.HoleLowering

/-!
# A weighted sum isolating the single trace

The reciprocal factorial ratio compensates the lowering matrix
element. The hole term telescopes against the particle term. The
remaining lowest orbitals are blocked unless the charge is exhausted.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open Finset
variable {n k p : ℕ}

theorem skip {M : Type*} [AddCommGroup M] (f : Fin n → M) (k : ℕ) :
    (∑ j : Fin n, if h : j.val+k < n then f ⟨j.val+k,h⟩ else 0) =
    ∑ j : Fin n with k ≤ j.val, f j := by
  let g (j : Fin n) := if h : j.val+k < n then f ⟨j.val+k,h⟩ else 0
  have e : ∑ j, g j = ∑ j : Fin n with j.val+k < n, g j := by
    symm
    refine sum_subset (filter_subset _ _) fun j _ hj => ?_
    simp only [mem_filter,mem_univ,true_and] at hj
    simp [g,hj]
  refine e.trans ?_
  refine sum_bij (fun j h => ⟨j.val+k,(mem_filter.mp h).2⟩) ?_ ?_ ?_ ?_
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _,Nat.le_add_left _ _⟩
  · intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
  · intro j hj
    have b := (mem_filter.mp hj).2
    exact ⟨⟨j.val-k, by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩,
      Fin.ext (Nat.sub_add_cancel b)⟩
  · intro j hj
    exact dite_eq_left (mem_filter.mp hj).2

theorem prefix_sum {M : Type*} [AddCommGroup M] (f : Fin n → M) (k : ℕ) :
    (∑ j : Fin n, (f j - if h : j.val+k < n then f ⟨j.val+k,h⟩ else 0)) =
      ∑ j : Fin n with j.val < k, f j := by
  rw [sum_sub_distrib,skip,sub_eq_iff_eq_add]
  simpa only [not_lt] using (sum_filter_add_sum_filter_not univ (fun j : Fin n => j.val < k) f).symm

def ratio (p j : ℕ) : ℝ := (j.factorial:ℝ) / (j+p).factorial

theorem ratio_pos (p j : ℕ) : 0 < ratio p j := by unfold ratio; positivity

theorem falling (a k : ℕ) (h : k ≤ a) :
    (a.descFactorial k : ℝ) = (a.factorial:ℝ) / (a-k).factorial := by
  rw [eq_div_iff (by positivity),mul_comm]
  exact_mod_cast Nat.factorial_mul_descFactorial h

theorem right_weight (j : ℕ) (h : k ≤ p) :
    ratio p j * (j+p).descFactorial k = ratio (p-k) j := by
  rw [falling _ _ (by omega),Nat.add_sub_assoc h]
  unfold ratio
  field_simp

theorem left_weight (j : ℕ) (h : k ≤ p) :
    ratio p j * (j+k).descFactorial k = ratio (p-k) (j+k) := by
  rw [falling _ _ (by omega),Nat.add_sub_cancel]
  unfold ratio
  rw [show j+k+(p-k) = j+p by omega]
  field_simp

def term (p : ℕ) (j : Fin n) := (ratio p j.val : ℂ) • excited p j
def dual (n p : ℕ) := ∑ j : Fin n, term p j

theorem down_term (j : Fin n) (hk : 0 < k) (h : k ≤ p) :
    down n k (term p j) = term (p-k) j -
      if e : j.val+k < n then term (p-k) ⟨j.val+k,e⟩ else 0 := by
  rw [term,map_smul, down_excited j hk h,smul_sub,smul_smul]
  simp only [term,← Complex.ofReal_natCast, ← Complex.ofReal_mul,right_weight j.val h]
  congr 1
  split
  · rw [smul_smul,← Complex.ofReal_mul,left_weight j.val h]
  · rw [smul_zero]

theorem down_dual (n : ℕ) (hk : 0 < k) (h : k ≤ p) :
    down n k (dual n p) = ∑ j : Fin n with j.val < k, term (p-k) j := by
  simp only [dual,map_sum,down_term _ hk h]
  exact prefix_sum (term (p-k)) k

theorem lower_vanish (hk : 0 < k) (h : k < p) (hp : p ≤ n) :
    down n k (dual n p) = 0 := by
  rw [down_dual n hk h.le]
  refine sum_eq_zero fun j hj => ?_
  have e := (mem_filter.mp hj).2
  rw [term,blocked (by omega) (by omega),smul_zero]

theorem lower_full (h : 0 < p) (hp : p ≤ n) : down n p (dual n p) = (p:ℂ) • sea n := by
  rw [down_dual n h le_rfl,Nat.sub_self]
  have e : (univ.filter fun j : Fin n => j.val < p).card = p := by
    rcases hp.eq_or_lt with rfl|a
    · simp
    · rw [show univ.filter (fun j : Fin n => j.val < p) = Iio (⟨p,a⟩ : Fin n) by
        ext; simp [Fin.lt_def], Fin.card_Iio]
  have z (j : Fin n) : term 0 j = sea n := by
    simp [term,move_zero,ratio, Nat.factorial_ne_zero]
  simp only [z, sum_const,e,Nat.cast_smul_eq_nsmul]

end
end Theory.MatrixOscillator.Slater
