import math.BellEnumeration
import physics.BellGrid

/-!
# Computable enclosures for the real Grothendieck constant of order three

This is an exhaustive algorithm, intended as a computability proof. It uses
only finite sets, rational arithmetic and comparison. For k grid points,
round each coefficient to a multiple of 1/(Nk²). Test all pairs of sign
vectors allowing slack 1/N, then divide by 1 + 1/N to restore validity.
-/
namespace Theory.BellEnumeration
open GrothendieckThree BellGrid

variable {N k : ℕ}

noncomputable section

theorem lower (N : ℕ) : 1 ≤ (estimate N : ℝ) ∧ (estimate N : ℝ) ≤ K := by
  obtain ⟨W,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (candidate N)
  rw [estimate,e,Rat.cast_max,Rat.cast_one]
  refine ⟨le_max_left _ _,max_le K_bounds.1 ?_⟩
  unfold candidate
  split
  · rename_i h
    have hp : 0 < 1 + 1/(N:ℝ) := by positivity
    have hf : Valid ((1 + 1/(N:ℝ))⁻¹ • form N _ W) := by
      intro s
      rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hp,mul_one,← cast_sign]
      have hs := (Rat.cast_le (K := ℝ)).mpr (h s)
      push_cast at hs
      exact hs
    rw [Rat.cast_div,cast_gram,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_one,
      Rat.cast_natCast,div_eq_inv_mul]
    exact grid_le hf
  · simpa using K_bounds.1

theorem upper (hN : 0 < N) : K ≤ (estimate N : ℝ) + 12/N := by
  have e : (12:ℝ)/N = 6/N + 6/N := by ring
  rw [e,← add_assoc]
  apply BellGrid.reduce hN
  intro F hf
  obtain ⟨W,hw⟩ := rounded hN (by unfold size; positivity) hf
  have ht (s : Signs (size N)) :
      pay N _ W (fun i j => sgn (s.1 i) * sgn (s.2 j)) ≤ 1 + 1/(N:ℚ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [cast_sign,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    linarith [(abs_le.mp (hw (vertex s) 1 (vertex_small s))).2,hf s]
  have hc : candidate N W ≤ estimate N :=
    le_max_of_le_right (Finset.le_sup' (candidate N) (Finset.mem_univ W))
  have hc' : (candidate N W : ℝ) ≤ (estimate N : ℝ) := by exact_mod_cast hc
  rw [candidate,ite_eq_left ht,Rat.cast_div,cast_gram,Rat.cast_add,Rat.cast_div,Rat.cast_one,
    Rat.cast_natCast,div_le_iff₀ (by positivity)] at hc'
  have h := (abs_le.mp (hw (realGram N) 3 (gram_small N))).1
  have hd := div_le_div_of_nonneg_right ((lower N).2.trans K_bounds.2) (Nat.cast_nonneg (α := ℝ) N)
  rw [mul_add,mul_one,mul_one_div] at hc'
  rw [show (6:ℝ)/N = 3/N + 3/N by ring]
  linarith

theorem enclose (n : ℕ) :
    (lo n : ℝ) ≤ 1/K ∧ 1/K ≤ (hi n : ℝ) ∧ hi n - lo n ≤ (1/2 : ℚ)^n := by
  have hm : 0 < mesh n := by unfold mesh; positivity
  have h := lower (mesh n)
  have he : 0 < (estimate (mesh n) : ℝ) := zero_lt_one.trans_le h.1
  refine ⟨?_,?_,?_⟩
  · unfold lo
    push_cast
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le K_bounds.1) (upper hm)
  · unfold hi
    push_cast
    exact one_div_le_one_div_of_le he h.2
  · let a := estimate (mesh n)
    let d := 12/(mesh n : ℚ)
    have hd : 0 < d := by unfold d; positivity
    have ha : 1 ≤ a := by exact_mod_cast h.1
    have ha' : 0 < a := zero_lt_one.trans_le ha
    have hd' : d = (1/2 : ℚ)^n := by
      simp [d,mesh]
      field_simp
    rw [← hd']
    change 1/a - 1/(a+d) ≤ d
    rw [div_sub_div _ _ ha'.ne' (by positivity : a+d ≠ 0), div_le_iff₀ (by positivity)]
    have hp : 1 ≤ a * (a+d) := one_le_mul_of_one_le_of_one_le ha (by linarith)
    nlinarith

end
end Theory.BellEnumeration
