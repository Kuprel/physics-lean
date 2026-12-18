import math.BellMoments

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

def root (k : ℕ) (x : ℝ) := x ^ (((k*2 : ℕ) : ℝ)⁻¹)

theorem root_pos {x : ℝ} (h : 0 < x) : 0 < root k x :=
  Real.rpow_pos_of_pos h _

theorem root_pow (hk : 0 < k) {x : ℝ} (h : 0 ≤ x) :
    root k x ^ (k*2) = x :=
  Real.rpow_inv_natCast_pow h (by positivity)

def score (N k : ℕ) := root k (total N k : ℝ)

/-- Positive root of a rational determinant ratio. -/
def coefficient (N k : ℕ) := root k (quotient N k : ℝ)

theorem coefficient_eq (N k : ℕ) : coefficient N k = 1 / score N k := by
  have h : 1 ≤ (total N k : ℝ) := by exact_mod_cast total_ge N k
  unfold coefficient score root
  rw [quotient_eq, Rat.cast_inv, Real.inv_rpow (by linarith : 0 ≤ (total N k : ℝ)), one_div]

theorem score_ge (hk : 0 < k) (N : ℕ) : 1 ≤ score N k := by
  have ht : 1 ≤ (total N k : ℝ) := by exact_mod_cast total_ge N k
  have hp := root_pos (k := k) (zero_lt_one.trans_le ht)
  apply le_of_pow_le_pow_left₀ (n := k*2) (by positivity) hp.le
  rw [one_pow, root_pow hk (by linarith)]
  exact ht

theorem abs_classical {m : ℕ} {F : Table m m →ₗ[ℝ] ℝ} (hf : Valid F) (s : Signs m) :
    |F (vertex s)| ≤ 1 := by
  have e : vertex (Bool.not ∘ s.1, s.2) = -vertex s := by
    ext i j
    simp only [vertex,product,Function.comp_apply,Pi.neg_apply]
    cases s.1 i <;> cases s.2 j <;> norm_num [bit]
  have h := hf (Bool.not ∘ s.1, s.2)
  rw [e,map_neg] at h
  exact abs_le.mpr ⟨by linarith, hf s⟩

theorem even_power (k : ℕ) (x : ℝ) : |x|^(k*2) = (x^k)^2 := by
  rw [Even.pow_abs (show Even (k*2) from ⟨k,mul_two k⟩),pow_mul]

theorem mass_cast (N k : ℕ) (W : Label N) :
    (mass N k W : ℝ) = 1 + ∑ s : Assignment N, |form N _ W (vertex s)| ^ (k*2) := by
  simp only [mass, classicalScore, Rat.cast_add, Rat.cast_one, Rat.cast_sum, Rat.cast_pow,
    cast_sign, even_power]

theorem weight_cast (N k : ℕ) (W : Label N) :
    (weight N k W : ℝ) = |form N _ W (realGram N)| ^ (k*2) / (mass N k W : ℝ) := by
  simp only [weight,signal,Rat.cast_div,Rat.cast_pow,cast_gram,even_power]

theorem normalized (hk : 0 < k) (W : Label N) :
    Valid ((root k (mass N k W : ℝ))⁻¹ • form N _ W) ∧
    Valid ((root k (mass N k W : ℝ))⁻¹ • (-form N _ W)) := by
  have hm : 0 < (mass N k W : ℝ) := by exact_mod_cast mass_pos N k W
  have hr := root_pos (k := k) hm
  have h (s : Assignment N) :
      |form N _ W (vertex s)| ≤ root k (mass N k W : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := k*2) (by positivity) hr.le
    rw [root_pow hk hm.le,mass_cast]
    have h₁ := Finset.single_le_sum (s := Finset.univ)
      (f := fun t : Assignment N => |form N _ W (vertex t)|^(k*2))
      (fun _ _ => by positivity) (Finset.mem_univ s)
    exact h₁.trans (le_add_of_nonneg_left zero_le_one)
  constructor
  · intro s
    rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hr,mul_one]
    exact (le_abs_self _).trans (h s)
  · intro s
    rw [LinearMap.smul_apply,LinearMap.neg_apply,smul_eq_mul,inv_mul_le_iff₀ hr,mul_one]
    exact (neg_le_abs _).trans (h s)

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

theorem weight_le_total (W : Label N) :
    (weight N k W : ℝ) ≤ (total N k : ℝ) := by
  apply Rat.cast_le.mpr
  exact (Finset.single_le_sum (f := weight N k) (fun i _ => weight_nonneg _ _ i)
    (Finset.mem_univ W)).trans (le_add_of_nonneg_left zero_le_one)

/-- No division by a score on the classical or quantum table is required. -/
theorem score_test (hk : 0 < k) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : 1 + (Fintype.card (Assignment N) : ℝ) ≤ a^(k*2))
    (W : Label N) (hw : ∀ s, |form N _ W (vertex s)| ≤ b) :
    form N _ W (realGram N) ≤ (a*b)*score N k := by
  have hm : 0 < (mass N k W : ℝ) := by exact_mod_cast mass_pos N k W
  have ht : 1 ≤ (total N k : ℝ) := by exact_mod_cast total_ge N k
  have hm' : (mass N k W : ℝ) ≤ (a*b)^(k*2) := by
    rw [mass_cast,mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
    rw [add_mul,one_mul]
    refine add_le_add (one_le_pow₀ hb) ?_
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun s _ =>
        pow_le_pow_left₀ (abs_nonneg _) (hw s) (k*2))
  have hq := weight_le_total (k := k) W
  rw [weight_cast,div_le_iff₀ hm,mul_comm (total N k : ℝ)] at hq
  have hs := score_ge hk N
  apply le_trans (le_abs_self _)
  apply le_of_pow_le_pow_left₀ (n := k*2) (by positivity) (by positivity)
  rw [mul_pow,score,root_pow hk (by linarith)]
  exact hq.trans (mul_le_mul_of_nonneg_right hm' (by linarith))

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
