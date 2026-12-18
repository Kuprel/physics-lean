import math.MassRephasing

/-!
# Positivity and simplicity of the ordered Yukawa spectrum
-/
namespace Theory.YukawaSpectrum
noncomputable section
open Matrix

variable {n : ℕ} {M : Mat n}

theorem simple_squared (hs : Function.Injective (singular M)) :
    Function.Injective (fun i => (singular M i : ℂ)^2) := by
  intro i j e
  dsimp only at e
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at e
  apply hs
  have p (i) : 0 ≤ singular M i := Real.sqrt_nonneg _
  nlinarith [p i,p j]

theorem positive (hm : M.det ≠ 0) (i : Fin n) : 0 < singular M i := by
  obtain ⟨b⟩ := svd M
  have h : (diagonal (fun j => (singular M j : ℂ))).det ≠ 0 := by
    rw [← b.diag, det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (det_ne_zero_of_right_inverse b.left) hm)
      (det_ne_zero_of_left_inverse b.right)
  rw [det_diagonal, Finset.prod_ne_zero_iff] at h
  have ht : singular M i ≠ 0 := by exact_mod_cast h i (Finset.mem_univ i)
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) ht.symm

end
end Theory.YukawaSpectrum
