import math.SlaterDifferential

/-!
# Lowering a one-particle excitation of the sea

A lowering that does not act on the excited particle can only
fill its hole. Interchanging the two columns contributes a minus
sign. This formula also covers blocked initial moves.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open Finset Equiv
variable {n p k : ℕ} {i j : Fin n}

theorem move_zero (j : Fin n) : excited 0 j = sea n := by
  rw [excited, ← ground_det]
  congr 1
  funext i
  by_cases h : i = j
  · subst i; exact (same _ _).trans (Nat.add_zero _)
  · exact other _ h

theorem on_particle (j : Fin n) (h : k ≤ p) :
    det (lower (move p j) j k) = excited (p-k) j := by
  unfold excited
  congr 1
  funext i
  by_cases e : i = j
  · subst i
    rw [lower,Function.update_self,same,same,Nat.add_sub_assoc h]
  · rw [lower,Function.update_of_ne e,other _ e,other _ e]

theorem on_hole (hk : 0 < k) (h : k ≤ p) (e : i.val = j.val+k) :
    det (lower (move p j) i k) = -excited (p-k) i := by
  have ne : i ≠ j := by intro u; subst i; omega
  rw [excited,← exchange _ ne]
  congr 1
  funext u
  by_cases hi : u = i
  · subst u
    rw [lower,Function.update_self,other p ne,Function.comp_apply,Equiv.swap_apply_left,
      other _ ne.symm,e,Nat.add_sub_cancel]
  by_cases hj : u = j
  · subst u
    rw [lower,Function.update_of_ne ne.symm,same,Function.comp_apply,Equiv.swap_apply_right,same]
    omega
  rw [lower,Function.update_of_ne hi,other p hj,Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne hi hj,other _ hi]

theorem no_move (p : ℕ) (hk : 0 < k) (hi : i ≠ j) (e : i.val ≠ j.val+k) :
    ((move p j i).descFactorial k : ℂ) • det (lower (move p j) i k) = 0 := by
  rw [other p hi]
  by_cases a : i.val < k
  · rw [Nat.descFactorial_of_lt a,Nat.cast_zero,zero_smul]
  let u : Fin n := ⟨i.val-k,by omega⟩
  have x : u ≠ i := by intro eq; have := congrArg Fin.val eq; dsimp [u] at this; omega
  have y : u ≠ j := by intro eq; have := congrArg Fin.val eq; dsimp [u] at this; omega
  have b : lower (move p j) i k u = lower (move p j) i k i := by
    rw [lower,Function.update_of_ne x,Function.update_self,other p y,other p hi]
  rw [collision x b,smul_zero]

theorem down_excited (j : Fin n) (hk : 0 < k) (h : k ≤ p) :
    down n k (excited p j) =
      ((j.val+p).descFactorial k : ℂ) • excited (p-k) j -
      if e : j.val+k < n then ((j.val+k).descFactorial k : ℂ) • excited (p-k) ⟨j.val+k,e⟩
      else 0 := by
  rw [excited, down_det,← add_sum_erase _ _ (mem_univ j),same,on_particle j h,sub_eq_add_neg]
  congr 1
  split
  next e =>
    let i : Fin n := ⟨j.val+k,e⟩
    have eq : i.val = j.val+k := rfl
    have ne : i ≠ j := by intro u; have := congrArg Fin.val u; omega
    rw [sum_eq_single_of_mem i (mem_erase.mpr ⟨ne,mem_univ _⟩)]
    · rw [other p ne,on_hole hk h eq,smul_neg,eq]
    · exact fun r hr ri => no_move p hk (mem_erase.mp hr).1 (fun a => ri (Fin.ext a))
  next e =>
    rw [neg_zero]
    exact sum_eq_zero fun r hr => no_move p hk (mem_erase.mp hr).1 (by omega)

end
end Theory.MatrixOscillator.Slater
