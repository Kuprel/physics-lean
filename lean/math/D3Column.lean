import math.D3Subtraction

/-!
# One spherical giant

A charge k single column lifts exactly the top k particles. Its
lowest lifted level is the only one with a hole below. Charge zero
denotes the vacuum in these formulas.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater Finset
open scoped Classical

variable {N k : ℕ}

def singleColumn (N k : ℕ) (h : k ≤ N) : Diagram N :=
  if d : 0 < k then
    oneIndex (P := positiveCharge) ⟨k,Nat.lt_succ_of_le h⟩ d
  else zeroIndex _

def columnTable (N k : ℕ) (h : k ≤ N) := ket (singleColumn N k h)

theorem column_zero (N : ℕ) : singleColumn N 0 (Nat.zero_le _) = zeroIndex positiveCharge := by
  simp [singleColumn]

theorem column_gaps (h : k ≤ N) (i : Fin N) :
    gaps N (singleColumn N k h) i = if i.val = N-k then 1 else 0 := by
  by_cases d : 0 < k
  · rw [singleColumn,dite_eq_left d,gap]
    let j : Slot N := ⟨k,Nat.lt_succ_of_le h⟩
    change Fintype.card {l : Fin 1 // j = column N i} = _
    have e : j = column N i ↔ i.val = N-k := by
      rw [Fin.ext_iff]
      change k = N-i.val ↔ _
      omega
    by_cases q : i.val = N-k <;> simp [e,q]
  have q : i.val ≠ N-k := by omega
  rw [ite_eq_right q,singleColumn,dite_eq_right d]
  rfl

theorem column_levels (h : k ≤ N) (i : Fin N) :
    levels (singleColumn N k h) i = if N-k ≤ i.val then i.val+1 else i.val := by
  change cumulative (gaps N (singleColumn N k h)) i = _
  rw [cumulative]
  simp_rw [column_gaps]
  by_cases d : N-k ≤ i.val
  · let b : Fin N := ⟨N-k,by omega⟩
    have e : b ∈ Iic i := mem_Iic.mpr d
    rw [ite_eq_left d,sum_eq_single_of_mem b e,ite_eq_left (show b.val = N-k by rfl)]
    exact fun j _ ne => ite_eq_right (fun p => ne (Fin.ext p))
  rw [ite_eq_right d,sum_eq_zero,add_zero]
  intro j hj
  have u : j.val ≤ i.val := Fin.le_def.mp (mem_Iic.mp hj)
  exact ite_eq_right (by omega)

def firstLift (h : k+1 ≤ N) : Fin N := ⟨N-(k+1),by omega⟩

theorem first_value (h : k+1 ≤ N) :
    levels (singleColumn N (k+1) h) (firstLift h) = N-k := by
  rw [column_levels,firstLift,ite_eq_left le_rfl]
  dsimp
  omega

theorem next_column (h : k+1 ≤ N) :
    Slater.lower (levels (singleColumn N (k+1) h)) (firstLift h) 1 =
      levels (singleColumn N k (by omega)) := by
  funext i
  rw [Slater.lower,first_value,column_levels]
  by_cases e : i = firstLift h
  · rw [e,Function.update_self,firstLift]
    dsimp
    split <;> omega
  have d : i.val ≠ N-(k+1) := fun p => e (Fin.ext p)
  rw [Function.update_of_ne e,column_levels]
  split_ifs <;> omega

theorem blocked_column (h : k+1 ≤ N) (i : Fin N) (ne : i ≠ firstLift h) :
    let s := levels (singleColumn N (k+1) h)
    (s i:ℂ) • det (Slater.lower s i 1) = 0 := by
  dsimp only
  have d : i.val ≠ N-(k+1) := fun e => ne (Fin.ext e)
  by_cases z : i.val = 0
  · rw [column_levels,ite_eq_right (by omega),z,Nat.cast_zero,zero_smul]
  let p : Fin N := ⟨i.val-1,by omega⟩
  have lt : p.val < i.val := by dsimp [p]; omega
  have u : p ≠ i := (Fin.lt_def.mpr lt).ne
  refine smul_eq_zero_of_right _ (Slater.collision u ?_)
  rw [Slater.lower,Function.update_of_ne u,Function.update_self,column_levels,column_levels]
  dsimp [p]
  split_ifs <;> omega

theorem fall_column (h : k+1 ≤ N) :
    fall N 1 (columnTable N (k+1) h) =
      ((N-k:ℕ):ℂ) • columnTable N k (by omega) := by
  apply faithful
  rw [fall_formula,map_smul,columnTable,columnTable,expand_ket,expand_ket,state,state,down_det]
  simp_rw [Nat.descFactorial_one]
  rw [sum_eq_single_of_mem (firstLift h) (mem_univ _)]
  · rw [next_column,first_value]
  exact fun i _ ne => blocked_column h i ne

end
end Theory.Giant.Sea
