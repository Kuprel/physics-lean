import math.BellMomentBounds
import physics.BellEnumeration

/-!
# Two-sided control of the moment ratio

Taking an even moment pays two finite factors. The inner sum is over
classical sign assignments. The outer sum is over quantized Bell forms.
Neither sum requires a maximizing assignment or a separating witness.
-/
namespace Theory.BellMoments
open GrothendieckThree BellGrid BellEnumeration
noncomputable section

variable {k N : ℕ}

theorem weight_le (hk : 0 < k) (W : Label N) :
    (weight N k W : ℝ) ≤ K^(k*2) := by
  have hm : 0 < (mass N k W : ℝ) := by exact_mod_cast mass_pos N k W
  have hr := root_pos (k := k) hm
  obtain ⟨h₁,h₂⟩ := normalized hk W
  have hu := grid_le h₁
  have hl := grid_le h₂
  rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hr] at hu
  rw [LinearMap.smul_apply,LinearMap.neg_apply,smul_eq_mul,inv_mul_le_iff₀ hr] at hl
  have habs : |form N _ W (realGram N)| ≤ root k (mass N k W : ℝ) * K :=
    abs_le.mpr ⟨by linarith only [hl], hu⟩
  have ht := pow_le_pow_left₀ (abs_nonneg _) habs (k*2)
  rw [mul_pow,root_pow hk hm.le,mul_comm (mass N k W : ℝ)] at ht
  rw [weight_cast,div_le_iff₀ hm]
  exact ht

theorem total_le (hk : 0 < k) (N : ℕ) :
    (total N k : ℝ) ≤ (1 + (Fintype.card (Label N) : ℝ)) * K^(k*2) := by
  rw [total,Rat.cast_add,Rat.cast_one,Rat.cast_sum,add_mul,one_mul]
  refine add_le_add (one_le_pow₀ K_bounds.1) ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun W _ => weight_le hk (N := N) W)

theorem score_upper (hk : 0 < k) {a : ℝ} (ha : 1 ≤ a)
    (h : 1 + (Fintype.card (Label N) : ℝ) ≤ a^(k*2)) :
    score N k ≤ a*K := by
  have hK := K_bounds.1
  have ht : 1 ≤ (total N k : ℝ) := by exact_mod_cast total_ge N k
  apply le_of_pow_le_pow_left₀ (n := k*2) (by positivity) (by positivity)
  rw [score,root_pow hk (by linarith),mul_pow]
  exact (total_le hk N).trans (mul_le_mul_of_nonneg_right h (by positivity))

/-- A bound for every experiment. Quantizing its directions costs 6/N and
rounding its coefficients costs 3/N on the quantum table and 1/N on signs. -/
theorem score_lower (hN : 0 < N) (hk : 0 < k) {a : ℝ} (ha : 1 ≤ a)
    (h : 1 + (Fintype.card (Assignment N) : ℝ) ≤ a^(k*2)) :
    K ≤ (a*(1+1/(N:ℝ)))*score N k + 9/(N:ℝ) := by
  rw [show (9:ℝ)/N = 3/N + 6/N by ring, ← add_assoc]
  apply BellGrid.reduce hN
  intro F hf
  obtain ⟨W, hw⟩ := rounded hN (by unfold size; positivity) hf
  have hv (s : Assignment N) : |form N _ W (vertex s)| ≤ 1+1/(N:ℝ) := by
    have hs := (abs_le.mp (hw (vertex s) 1 (vertex_small s)))
    have hc := abs_le.mp (abs_classical hf s)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht := score_test hk ha (le_add_of_nonneg_right (by positivity)) h W hv
  have hx := (abs_le.mp (hw (realGram N) 3 (gram_small N))).1
  linarith only [ht,hx]

end
end Theory.BellMoments
