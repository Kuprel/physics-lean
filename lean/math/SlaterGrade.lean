import math.SeaDualNorm
import math.TracelessPowers

/-!
# Charge and trace pairings after removing the mean

A particle lifted by p has charge p above the sea. The difference
between a centered trace and a raw power sum is divisible by the
first power sum, which annihilates the dual pairing.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset CompletedFock
open scoped InnerProductSpace
variable {n p k : ℕ}

theorem det_grade (s : Levels n) : (det s).IsHomogeneous (∑ j, s j) := by
  rw [expansion]
  apply IsHomogeneous.sum _ _ _
  intro σ _
  have h : (product s σ).IsHomogeneous (∑ j, s j) :=
    IsHomogeneous.prod _ _ _ fun i _ => by simpa using (isHomogeneous_X ℂ (σ i)).pow (s i)
  rcases Int.units_eq_one_or σ.sign with e | e
  · simpa [e] using h
  · simpa [e,Units.smul_def] using h.neg

theorem move_sum (p : ℕ) (j : Fin n) : (∑ i, move p j i) = p + ground n := by
  have g : ground n = ∑ i : Fin n, i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id,ground_value]
  rw [g,← add_sum_erase _ (move p j) (mem_univ j),same,
    ← add_sum_erase _ Fin.val (mem_univ j), add_comm j.val, add_assoc]
  exact congrArg (fun u => p + (j.val + u))
    (sum_congr rfl fun _ hi => other _ (mem_erase.mp hi).1)

theorem dual_grade (n p : ℕ) : (dual n p).IsHomogeneous (p + ground n) := by
  unfold dual
  apply IsHomogeneous.sum _ _ _
  intro j _
  rw [term,smul_eq_C_mul,excited,← move_sum p j]
  exact (det_grade _).C_mul _

theorem centered_difference (n k : ℕ) :
    power n 1 ∣ particlePower n k - power n k := by
  have h : power n 1 ∣ mean n := by
    simp only [power,pow_one,mean]
    exact dvd_mul_left _ _
  unfold particlePower power
  rw [← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  exact dvd_trans (by simpa using h : power n 1 ∣ X i - mean n - X i)
    (sub_dvd_pow_sub_pow _ _ _)

theorem change_pair (h : 1 < p) (hp : p ≤ n) (k : ℕ) (q : Poly (Fin n)) :
    ⟪embed (particlePower n k * q),embed (dual n p)⟫_ℂ =
      ⟪embed (power n k * q),embed (dual n p)⟫_ℂ := by
  obtain ⟨r,e⟩ := centered_difference n k
  rw [← sub_eq_zero,← inner_sub_left,← map_sub,← sub_mul,e,mul_assoc,
    product_pair zero_lt_one h hp]

theorem single_pair (h : 1 < p) (hp : p ≤ n) :
    ⟪embed (particlePower n p * sea n),embed (dual n p)⟫_ℂ =
      (p:ℂ) * ⟪embed (sea n),embed (sea n)⟫_ℂ := by
  rw [change_pair h hp,trace_pair (by omega) hp]

theorem lower_pair (hk : 0 < k) (h : k < p) (hp : p ≤ n) (q : Poly (Fin n)) :
    ⟪embed (particlePower n k * q),embed (dual n p)⟫_ℂ = 0 := by
  rw [change_pair (by omega) hp,product_pair hk h hp]

end
end Theory.MatrixOscillator.Slater
