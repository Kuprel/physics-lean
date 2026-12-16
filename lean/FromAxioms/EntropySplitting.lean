import FromAxioms.Shannon

/-!
# Entropy of two overlapping distributions

Keep the mass of a nonnegative vector explicit. Splitting off the common
part of two distributions then costs at most the entropy of a binary flag.
All entropies here are in nats.
-/

namespace FromAxioms.EntropySplitting

open Real Finset Shannon
noncomputable section

variable {ι : Type*} [Fintype ι] {p q : ι → ℝ} {a b : ℝ}

theorem entropy_sum (p : ι → ℝ) :
    shannon 1 p = ∑ i, negMulLog (p i) := by
  simp [shannon, negMulLog, sum_neg_distrib]

theorem entry_le_mass (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = a) (i : ι) :
    p i ≤ a :=
  (single_le_sum (s := univ) (fun j _ => hp j) (mem_univ i)).trans_eq ha

theorem entropy_nonneg (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = 1) :
    0 ≤ shannon 1 p := by
  rw [entropy_sum]
  exact sum_nonneg fun i _ => negMulLog_nonneg (hp i) (entry_le_mass hp ha i)

theorem entropy_scale (t : ℝ) (ha : ∑ i, p i = 1) :
    shannon 1 (fun i => t * p i) = negMulLog t + t * shannon 1 p := by
  simp only [entropy_sum, negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, ha, one_mul]

private theorem scale_div {x t : ℝ} (hx : 0 ≤ x) (h : x ≤ t) :
    t * (x / t) = x := by
  by_cases ht : t = 0
  · simp [ht, show x = 0 by linarith]
  exact mul_div_cancel₀ x ht

theorem entropy_normalize (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = a) :
    shannon 1 p = negMulLog a + a * shannon 1 (fun i => p i / a) := by
  by_cases h : a = 0
  · have hz : p = 0 := funext fun i => le_antisymm ((entry_le_mass hp ha i).trans_eq h) (hp i)
    simp [hz, h, entropy_sum]
  have hs : ∑ i, p i / a = 1 := by rw [← sum_div, ha, div_self h]
  simpa only [funext (fun i => scale_div (hp i) (entry_le_mass hp ha i))] using
    entropy_scale a hs

theorem entropy_mass_le (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = a) :
    shannon 1 p ≤ negMulLog a + a * log (Fintype.card ι) := by
  rw [entropy_normalize hp ha]
  have h : 0 ≤ a := (sum_nonneg (fun i _ => hp i)).trans_eq ha
  rcases h.eq_or_lt with hz | hpos
  · simp [← hz]
  have hs : ∑ i, p i / a = 1 := by rw [← sum_div, ha, div_self hpos.ne']
  have hu := shannon_le_log 1 _ zero_lt_one (fun i => div_nonneg (hp i) h) hs
  rw [one_mul] at hu
  exact add_le_add_right (mul_le_mul_of_nonneg_left hu h) _

private theorem term_le {x t : ℝ} (hx : 0 ≤ x) (h : x ≤ t) :
    -x * log t ≤ negMulLog x := by
  rcases hx.eq_or_lt with he | hl
  · simp [← he]
  exact mul_le_mul_of_nonpos_left (log_le_log hl h) (neg_nonpos.mpr hx)

theorem mass_le_entropy (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = a) :
    negMulLog a ≤ shannon 1 p := by
  rw [entropy_sum]
  have h := sum_le_sum (s := univ) (fun i _ => term_le (hp i) (entry_le_mass hp ha i))
  rwa [← sum_mul, sum_neg_distrib, ha] at h

theorem entropy_add_le (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    shannon 1 (p + q) ≤ shannon 1 p + shannon 1 q := by
  rw [entropy_sum, entropy_sum, entropy_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.add_apply, negMulLog, neg_add, add_mul]
  exact add_le_add (term_le (hp i) (le_add_of_nonneg_right (hq i)))
    (term_le (hq i) (le_add_of_nonneg_left (hp i)))

/-- Mixing two normalized vectors increases entropy. The statement in
terms of masses also covers a component of weight zero. -/
theorem le_entropy_add (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ha : ∑ i, p i = a) (hb : ∑ i, q i = b) :
    shannon 1 p + shannon 1 q - negMulLog a - negMulLog b + negMulLog (a + b) ≤
      shannon 1 (p + q) := by
  have h : 0 ≤ a := (sum_nonneg (fun i _ => hp i)).trans_eq ha
  have k : 0 ≤ b := (sum_nonneg (fun i _ => hq i)).trans_eq hb
  have hab : ∑ i, (p + q) i = a + b := by simp [sum_add_distrib, ha, hb]
  rw [entropy_normalize hp ha, entropy_normalize hq hb,
    entropy_normalize (p := p + q) (fun i => add_nonneg (hp i) (hq i)) hab]
  suffices a * shannon 1 (fun i => p i / a) + b * shannon 1 (fun i => q i / b) ≤
      (a + b) * shannon 1 (fun i => (p + q) i / (a + b)) by linarith
  rcases (add_nonneg h k).eq_or_lt with hz | ht
  · simp [show a = 0 by linarith, show b = 0 by linarith]
  rw [entropy_sum, entropy_sum, entropy_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hj := concaveOn_negMulLog.2 (Set.mem_Ici.mpr (div_nonneg (hp i) h))
    (Set.mem_Ici.mpr (div_nonneg (hq i) k)) (div_nonneg h ht.le) (div_nonneg k ht.le)
    (by rw [← add_div, div_self ht.ne'])
  simp only [smul_eq_mul, div_mul_eq_mul_div, scale_div (hp i) (entry_le_mass hp ha i),
    scale_div (hq i) (entry_le_mass hq hb i), ← add_div] at hj
  exact (div_le_iff₀ ht).mp hj |>.trans_eq (mul_comm _ _)

end
end FromAxioms.EntropySplitting
