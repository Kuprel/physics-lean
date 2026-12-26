import math.D3Hook
import math.D3Emission
import math.D3ColumnNorm

/-!
# Lowering from a single column

In the one-hole representation there are two candidate final
determinants. Unless the entire charge is removed, the particle
term collides with the sea and only the moving hole survives.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater Finset

variable {N k q : ℕ}

theorem zero_fall (x : Table N) : fall N 0 x = (N:ℂ) • x := by
  apply faithful
  rw [fall_formula,map_smul,down_apply]
  simp [jets,Nat.cast_smul_eq_nsmul]

theorem hook_at (h : k ≤ N) (j : Fin N) (e : j.val = N-k) :
    expand N (columnTable N k h) = (-1:ℂ)^(k-1) • excited k j := by
  cases k with
  | zero => omega
  | succ k =>
    have u : firstLift h = j := Fin.ext e.symm
    rw [hook,u,Nat.succ_sub_one]

theorem fall_all (h : k ≤ N) (d : 0 < k) :
    fall N k (columnTable N k h) =
      (jumpSign N k * ((N-k+1:ℕ).ascFactorial k:ℂ)) • columnTable N (k-k) (by omega) := by
  let j : Fin N := ⟨N-k,by omega⟩
  have e : j.val = N-k := rfl
  have f : j.val+k = N := by omega
  have t : (-1:ℂ)^(k-1) = -(-1:ℂ)^k := by
    nth_rw 2 [← Nat.sub_add_cancel d]
    rw [pow_succ,mul_neg_one,neg_neg]
  apply faithful
  rw [fall_formula,hook_at h j e,map_smul,down_excited j d le_rfl,
    dite_eq_right (show ¬ j.val+k < N by omega),sub_zero]
  simp only [Nat.sub_self]
  rw [move_zero,map_smul,
    columnTable,column_zero,expand_ket,state,rest,ground_det,smul_smul,
    jumpSign,ite_eq_right d.ne',t,e,Nat.add_descFactorial_eq_ascFactorial]

theorem fall_less (h : k ≤ N) (d : 0 < q) (u : q < k) :
    fall N q (columnTable N k h) =
      (jumpSign N q * ((N-k+1:ℕ).ascFactorial q:ℂ)) • columnTable N (k-q) (by omega) := by
  let j : Fin N := ⟨N-k,by omega⟩
  have e : j.val = N-k := rfl
  have f : j.val+q < N := by omega
  let i : Fin N := ⟨j.val+q,f⟩
  have v : i.val = N-(k-q) := by dsimp only [i]; omega
  have t : (-1:ℂ)^(k-1) = (-1)^q * (-1)^(k-q-1) := by
    rw [← pow_add,show q+(k-q-1) = k-1 by omega]
  apply faithful
  rw [fall_formula,hook_at h j e,map_smul,down_excited j d u.le,
    dite_eq_left f,blocked (by omega) (by omega : j.val+(k-q) < N),smul_zero,zero_sub,
    smul_neg,smul_smul,map_smul,hook_at _ i v,smul_smul,jumpSign,ite_eq_right d.ne',t,
    Nat.add_descFactorial_eq_ascFactorial,← neg_smul]
  congr 1
  rw [e]
  ring

theorem jump_column (h : k ≤ N) (u : q ≤ k) :
    fall N q (columnTable N k h) =
      (jumpSign N q * ((N-k+1:ℕ).ascFactorial q:ℂ)) • columnTable N (k-q) (by omega) := by
  by_cases z : q = 0
  · subst q
    simp [zero_fall,jumpSign]
  rcases u.eq_or_lt with rfl|l
  · exact fall_all h (by omega)
  exact fall_less h (by omega) l

end
end Theory.Giant.Sea
