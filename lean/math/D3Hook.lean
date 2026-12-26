import math.D3Elementary
import math.SeaDualNorm
import Mathlib.GroupTheory.Perm.Fin

/-!
# A single column as a one-hole excitation

The same filled set arises from moving the particle at N−k to N.
Reordering that excitation introduces the sign (−1)^(k−1).
Only this one term pairs with the reciprocal-weighted trace dual.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater CompletedFock
open scoped InnerProductSpace

variable {N k : ℕ}

def top (N : ℕ) [NeZero N] : Fin N := ⟨N-1,by have := NeZero.pos N; omega⟩

theorem as_move [NeZero N] (h : k+1 ≤ N) :
    levels (singleColumn N (k+1) h) =
      move (k+1) (firstLift h) ∘ Fin.cycleIcc (firstLift h) (top N) := by
  let b := firstLift h
  have f : b.val = N-(k+1) := rfl
  have l : (top N).val = N-1 := rfl
  funext i
  rw [Function.comp_apply,column_levels]
  by_cases u : i < b
  · rw [Fin.cycleIcc_of_lt u,other _ u.ne,ite_eq_right (by rw [← f]; exact not_le.mpr u)]
  have ge := le_of_not_gt u
  rw [ite_eq_left (show N-(k+1) ≤ i.val from ge)]
  by_cases q : i = top N
  · subst i
    rw [Fin.cycleIcc_of_last ge,same,l,firstLift]
    dsimp
    omega
  have w : i.val ≠ (top N).val := fun e => q (Fin.ext e)
  have v : i < top N := Fin.lt_def.mpr (by omega)
  have d : (i+1).val = i.val+1 := Fin.val_add_one_of_lt' (i := i) (by omega)
  have ne : i+1 ≠ b := by
    intro e
    have p := congrArg Fin.val e
    have g : b.val ≤ i.val := ge
    omega
  rw [Fin.cycleIcc_of_ge_of_lt ge v,other _ ne,d]

theorem hook (h : k+1 ≤ N) :
    expand N (columnTable N (k+1) h) = (-1:ℂ)^k • excited (k+1) (firstLift h) := by
  let : NeZero N := ⟨by omega⟩
  have d : firstLift h ≤ top N := by
    rw [Fin.le_def,firstLift,top]
    dsimp
    omega
  have e : (top N).val - (firstLift h).val = k := by
    rw [top,firstLift]
    dsimp
    omega
  rw [columnTable,expand_ket,state,as_move,Slater.permute,Fin.sign_cycleIcc_of_le d,e,
    excited,MvPolynomial.smul_eq_C_mul]
  simp

theorem paired_move (j : Fin N) (d : 0 < k) (h : N ≤ j.val+k) :
    ⟪embed (excited k j),embed (dual N k)⟫_ℂ = ⟪embed (sea N),embed (sea N)⟫_ℂ := by
  have e := row_pair d j
  rw [ite_eq_left h,Slater.term,map_smul,inner_smul_left,Complex.conj_ofReal] at e
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ratio_pos _ _).ne') e

theorem column_pair (h : k ≤ N) (d : 0 < k) :
    ⟪embed (expand N (columnTable N k h)),embed (dual N k)⟫_ℂ =
      (-1:ℂ)^(k-1) * ⟪embed (sea N),embed (sea N)⟫_ℂ := by
  cases k with
  | zero => omega
  | succ k =>
    have u : N ≤ (firstLift h).val + (k+1) := by
      rw [firstLift]
      dsimp
      omega
    rw [hook,map_smul,inner_smul_left,paired_move _ d u]
    simp

end
end Theory.Giant.Sea
