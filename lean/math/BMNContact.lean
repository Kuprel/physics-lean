import math.BMNTrace

/-!
# The contact correction forced by the two neighboring letters
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Matrix
variable {J : ℕ}

def edge (J : ℕ) : Line J := fun i => if i.val = 0 ∨ i.val = J then 1 else 0
def boundary (J : ℕ) : Operator J := diagonal (edge J)

def weighted (u : Line J) := jump J 1 *ᵥ u + boundary J *ᵥ (jump J 1 *ᵥ u)

theorem boundary_read (u : Line J) {p : ℕ} (hp : p ≤ J) :
    read (boundary J *ᵥ u) p = (if p = 0 ∨ p = J then 1 else 0) * read u p := by
  rw [read_at _ hp,read_at _ hp,boundary,mulVec_diagonal]
  rfl

theorem weighted_read (u : Line J) {p : ℕ} (hp : p ≤ J) :
    read (weighted u) p =
      (1 + if p = 0 ∨ p = J then 1 else 0) * (backward 1 u p + forward 1 u p) := by
  rw [weighted,read_add,boundary_read _ hp,read_jump _ _ hp,add_mul,one_mul]

theorem flux (u : Line J) {p : ℕ} (hp : p < J) :
    read (weighted u) p - read (weighted u) (p+1) =
      4*(read u p - read u (p+1)) - forward 2 u p + backward 2 u (p+1) := by
  rw [weighted_read _ hp.le,weighted_read _ hp]
  unfold backward forward
  have a : p ≠ J := by omega
  have b : p+1 ≤ J := hp
  simp only [a,or_false,Nat.succ_ne_zero,false_or,b,ite_true,
    show p+1-2 = p-1 by omega,
    show p+1+1 = p+2 by omega,show 2 ≤ p+1 ↔ 1 ≤ p by omega]
  by_cases h : p = 0
  · subst p
    by_cases k : 1 = J
    · subst J
      norm_num
      ring
    simp [k,show 2 ≤ J by omega]
    ring
  have e : 1 ≤ p := by omega
  by_cases k : p+1 = J
  · simp [h,e,k,show 1 ≤ J by omega,show J-1 = p by omega,show ¬p+2 ≤ J by omega]
    ring
  simp [h,e,k,show p+2 ≤ J by omega]
  ring

theorem contact_read (u : Line J) {p : ℕ} (hp : p ≤ J) :
    read (jump J 1 *ᵥ weighted u) p =
      4*read (jump J 1 *ᵥ u) p - read (jump J 2 *ᵥ u) p := by
  rw [read_jump _ _ hp,read_jump _ _ hp,read_jump _ _ hp]
  by_cases a : p = 0
  · subst p
    by_cases b : 0 < J
    · have l := flux u (p := 0) b
      simp only [backward,Nat.reduceLeDiff,ite_false,zero_add] at l ⊢
      rw [forward,ite_eq_left (by omega),forward,ite_eq_left (by omega)]
      change read (weighted u) 0 - read (weighted u) 1 = _
      rw [l]
      ring
    have : J = 0 := by omega
    subst J
    norm_num [backward,forward]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a
  simp only [Nat.succ_eq_add_one] at hp ⊢
  have l := flux u (p := k) hp
  rw [backward,ite_eq_left (by omega),Nat.add_sub_cancel,backward,ite_eq_left (by omega),
    Nat.add_sub_cancel]
  by_cases b : k+1 < J
  · have r := flux u b
    have cross : backward 2 u (k+1+1) = -forward 2 u k := by
      simp [backward,forward,show k+2 ≤ J by omega]
    rw [cross] at r
    rw [forward,ite_eq_left (by omega),forward,ite_eq_left (by omega)]
    linear_combination r - l
  have e : k+1 = J := by omega
  have lo : forward 2 u k = 0 := ite_eq_right (by omega)
  have hi : forward 2 u (k+1) = 0 := ite_eq_right (by omega)
  rw [lo] at l
  rw [forward,ite_eq_right (by omega),forward,ite_eq_right (by omega),hi]
  linear_combination -l


theorem contact (u : Line J) :
    second J *ᵥ u =
      (-1/4:ℝ) • (first J *ᵥ (first J *ᵥ u) +
        first J *ᵥ (boundary J *ᵥ (first J *ᵥ u))) := by
  have e : jump J 1 *ᵥ weighted u = (4:ℝ) • (jump J 1 *ᵥ u) - jump J 2 *ᵥ u := by
    funext i
    simpa [Pi.smul_apply,Pi.sub_apply] using contact_read u (Nat.le_of_lt_succ i.isLt)
  unfold first second
  simp only [smul_mulVec,add_mulVec,mulVec_smul,← smul_add,← mulVec_add]
  change (-16:ℝ) • (jump J 1 *ᵥ u) + (4:ℝ) • (jump J 2 *ᵥ u) =
    (-1/4:ℝ) • ((4:ℝ) • ((4:ℝ) • (jump J 1 *ᵥ weighted u)))
  rw [e]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

end
end Theory.PlaneWave
