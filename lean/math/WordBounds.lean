import math.WordFactorial

/-!
# Iterating a quadratic insertion

Given a factorial bound after any linear map on words, estimate the
same map on a word with a fresh creation or annihilation. The two
powers of the word length from the choice of the contracted legs are
absorbed by the two missing factorial factors.
-/
namespace Theory.WordWeights
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies SingletClusters
open SingletMinor (Slots)
open scoped InnerProductSpace

variable {k n : ℕ} {m : ℝ} {H I K E : Type}
  [NormedAddCommGroup H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : I → H} {f : Prep I → K} {L : K →ₗ[ℂ] E}

def Bound (x : I → H) (f : Prep I → K) (L : K →ₗ[ℂ] E) (n : ℕ) (m : ℝ) :=
  ∀ {k : ℕ} (p : Slots k → I), ‖L (f ⟨k,p⟩)‖ ≤ scale (k+n) * m * weight x p

theorem Bound.create_le (b : Bound x f L n m) (z : Fin 2 → I) (p : Slots k → I) :
    ‖L (create z f ⟨k,p⟩)‖ ≤ scale (k+(n+1)) * m * (cost x z * weight x p) := by
  have h := b (prepend z p)
  rw [insert,show k+1+n = k+(n+1) by omega] at h
  exact h

theorem component {w B C : ℝ} {a b : ℂ} {v : K} (d : 0 ≤ B)
    (e : ‖a‖ ≤ 1) (u : ‖L v‖ ≤ B*w) (l : ‖b‖ * w ≤ C) :
    ‖L ((a*b) • v)‖ ≤ B*C := by
  rw [map_smul,norm_smul,norm_mul,mul_assoc]
  apply (mul_le_of_le_one_left (by positivity) e).trans
  apply (mul_le_mul_of_nonneg_left u (norm_nonneg b)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left l d

variable [InnerProductSpace ℂ H] {t : ℂ}

theorem Bound.remove_le (b : Bound x f L n m) (v : 0 ≤ m) (d : ‖t‖ ≤ 1)
    (z : Fin 2 → I) (p : More k → I) :
    ‖L (erasePair t x z f p)‖ ≤ scale (k+1+(n+1)) * m * (cost x z * weight x p) := by
  let P := cost x z * weight x p
  let B := scale (k+n) * m
  have o : 0 ≤ B := mul_nonneg (positive _).le v
  have w : 0 ≤ P := mul_nonneg (cost_nonneg _ _) (nonneg _ _)
  have l : ‖(2:ℂ)⁻¹ * t‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ half_le (norm_nonneg _) d
  have g (a : More k) :
      ‖L (((2:ℂ)⁻¹ * closeValue (tip x z) (x ∘ p) a) • f ⟨k,survivor p a⟩)‖ ≤ B * P :=
    component o half_le (b _) (closing x p a z)
  have h (a : More k) (j : Slots k) :
      ‖L (((2:ℂ)⁻¹ * t * tieValue (tip x z) (x ∘ p) a j) • f ⟨k,connect p a j⟩)‖ ≤ B * P :=
    component o l (b _) (joining x p a z j)
  rw [erasePair,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : More k, (B*P + ∑ _ : Slots k, B*P) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [map_add,map_sum]
      exact (norm_add_le _ _).trans (add_le_add (g a)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => h a j))))
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,More,Slots,Legs,
        Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
      have e := mul_le_mul_of_nonneg_right (cost_step k n) (mul_nonneg v w)
      unfold B P at *
      linarith only [e]

theorem Bound.destroy_le (b : Bound x f L n m) (v : 0 ≤ m) (d : ‖t‖ ≤ 1)
    (z : Fin 2 → I) (p : Slots k → I) :
    ‖L (annihilate t x z f ⟨k,p⟩)‖ ≤ scale (k+(n+1)) * m * (cost x z * weight x p) := by
  cases k with
  | zero =>
    rw [annihilate,map_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (positive _).le v)
      (mul_nonneg (cost_nonneg _ _) (nonneg _ _))
  | succ k => exact b.remove_le v d z p

end
end Theory.WordWeights
