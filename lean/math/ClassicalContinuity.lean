import math.EntropySplitting

/-!
# Sharp continuity on a finite alphabet

The positive excess has a missing coordinate. Keeping track of this
coordinate gives the factor `log (d - 1)`, including for two outcomes.
-/

namespace Theory.ClassicalContinuity

open Finset Real Shannon EntropySplitting
noncomputable section

variable {ι : Type*} [Fintype ι] {p q : ι → ℝ}

/-- Mass of the positive excess, equal to total variation for probabilities. -/
def variation (p q : ι → ℝ) := ∑ i, max (p i - q i) 0

theorem variation_nonneg (p q : ι → ℝ) : 0 ≤ variation p q :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem variation_swap (ha : ∑ i, p i = 1) (hb : ∑ i, q i = 1) :
    variation q p = variation p q := by
  apply sub_eq_zero.mp
  unfold variation
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i, (q i - p i) := sum_congr rfl fun i _ => by grind
    _ = 0 := by rw [sum_sub_distrib, ha, hb, sub_self]

/-- The excess also equals the maximal bias of a [0,1]-valued
readout. A deterministic yes/no test attains it. -/
theorem variation_sharp (tp : ∑ i, p i = 1) (tq : ∑ i, q i = 1) :
    IsGreatest {r : ℝ | ∃ f : ι → ℝ, (∀ i, f i ∈ Set.Icc 0 1) ∧
      r = |(∑ i, p i * f i) - ∑ i, q i * f i|} (variation p q) := by
  have upper (a b f : ι → ℝ) (hf : ∀ i, f i ∈ Set.Icc 0 1) :
      (∑ i, a i * f i) - ∑ i, b i * f i ≤ variation a b := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sub_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) (hf i).1).trans
      (mul_le_of_le_one_right (le_max_right _ _) (hf i).2)
  constructor
  · let f := fun i => if q i ≤ p i then (1:ℝ) else 0
    refine ⟨f,fun i => by unfold f; split <;> simp,?_⟩
    have eq : (∑ i, p i * f i) - ∑ i, q i * f i = variation p q := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : q i ≤ p i
      · simp [f,h]
      · simp [f,h,max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]
    rw [eq,abs_of_nonneg (variation_nonneg _ _)]
  · rintro _ ⟨f,hf,rfl⟩
    exact abs_sub_le_iff.mpr ⟨upper p q f hf,(upper q p f hf).trans_eq (variation_swap tp tq)⟩

theorem sum_abs_delta (tp : ∑ i, p i = 1) (tq : ∑ i, q i = 1) :
    ∑ i, |p i - q i| = 2 * variation p q := by
  rw [two_mul,← variation_swap tp tq]
  conv_rhs => rhs; rw [variation_swap tp tq]
  rw [variation,variation,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (q i) (p i) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h),zero_add]
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h),add_zero,neg_sub]

theorem variation_zero_iff (tp : ∑ i, p i = 1) (tq : ∑ i, q i = 1) :
    variation p q = 0 ↔ p = q := by
  constructor
  · intro h
    have e := sum_abs_delta tp tq
    rw [h,mul_zero] at e
    funext i
    exact sub_eq_zero.mp (abs_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (p j - q j))).mp e i (mem_univ i)))
  · rintro rfl
    simp [variation]

theorem qary_eq (d : ℕ) (hd : 1 ≤ d) (t : ℝ) :
    qaryEntropy d t = negMulLog t + negMulLog (1 - t) + t * log ((d - 1 : ℕ) : ℝ) := by
  simp [qaryEntropy, binEntropy, negMulLog, Nat.cast_sub hd]
  ring

theorem missing_coordinate (ha : ∑ i, p i = 1) (hb : ∑ i, q i = 1) :
    ∃ j, p j ≤ q j := by
  have hs : (univ : Finset ι).Nonempty := by
    by_contra! h
    simp [h] at ha
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le hs (ha.trans hb.symm).le
  exact ⟨j, hj⟩

variable [DecidableEq ι]

theorem entropy_erase (hp : ∀ i, 0 ≤ p i) (j : ι) {t : ℝ}
    (ht : ∑ i ∈ univ.erase j, p i = t) :
    shannon 1 p ≤ negMulLog (p j) + negMulLog t +
      t * log ((Fintype.card ι - 1 : ℕ) : ℝ) := by
  have h := entropy_mass_le (p := fun i : ↥(univ.erase j) => p i) (fun i => hp i)
    ((sum_coe_sort _ p).trans ht)
  rw [entropy_sum, sum_coe_sort _ (fun i => negMulLog (p i)), Fintype.card_coe,
    card_erase_of_mem (mem_univ _), card_univ] at h
  rw [entropy_sum, ← add_sum_erase _ _ (mem_univ j)]
  linarith

theorem one_coordinate (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = 1) (j : ι) :
    shannon 1 p ≤ qaryEntropy (Fintype.card ι) (1 - p j) := by
  have h := entropy_erase hp j (t := 1 - p j)
    (by rw [sum_erase_eq_sub (mem_univ _), ha])
  rw [qary_eq _ (Fintype.card_pos_iff.mpr ⟨j⟩), sub_sub_cancel, add_comm _ (negMulLog (p j))]
  exact h

theorem variation_le_complement (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ha : ∑ i, p i = 1) {j : ι} (hj : p j ≤ q j) :
    variation p q ≤ 1 - p j := by
  unfold variation
  rw [← add_sum_erase _ _ (mem_univ j), max_eq_right (sub_nonpos.mpr hj), zero_add,
    ← ha, ← sum_erase_eq_sub (mem_univ j)]
  exact sum_le_sum fun i _ => max_le (sub_le_self _ (hq i)) (hp i)

/-- The one-sided form is convenient when the two distributions arise
by reading both states in the eigenbasis of the second one. -/
theorem entropy_difference (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ha : ∑ i, p i = 1) (hb : ∑ i, q i = 1) :
    shannon 1 p - shannon 1 q ≤ qaryEntropy (Fintype.card ι) (variation p q) := by
  let c := fun i => min (p i) (q i)
  let x := fun i => max (p i - q i) 0
  let y := fun i => max (q i - p i) 0
  have hc : ∀ i, 0 ≤ c i := fun i => le_min (hp i) (hq i)
  have hx : ∀ i, 0 ≤ x i := fun _ => le_max_right _ _
  have hy : ∀ i, 0 ≤ y i := fun _ => le_max_right _ _
  have hpx : c + x = p := funext fun i => by simp only [Pi.add_apply, c, x]; grind
  have hqy : c + y = q := funext fun i => by simp only [Pi.add_apply, c, y]; grind
  have ht : ∑ i, x i = variation p q := rfl
  have hu : ∑ i, y i = variation p q := variation_swap ha hb
  have hs : ∑ i, c i = 1 - variation p q := by
    apply eq_sub_iff_add_eq.mpr
    rw [← ht, ← sum_add_distrib]
    exact (congrArg (fun r : ι → ℝ => ∑ i, r i) hpx).trans ha
  obtain ⟨j, hj⟩ := missing_coordinate ha hb
  have hz : x j = 0 := max_eq_right (sub_nonpos.mpr hj)
  have h₁ := entropy_add_le hc hx
  have h₂ := le_entropy_add hc hy hs hu
  have h₃ := entropy_erase hx j (t := variation p q)
    (by rw [sum_erase_eq_sub (mem_univ j), ht, hz, sub_zero])
  have h₄ := mass_le_entropy hy hu
  rw [hpx] at h₁
  rw [hqy, sub_add_cancel, negMulLog_one] at h₂
  rw [hz, negMulLog_zero] at h₃
  rw [qary_eq _ (Fintype.card_pos_iff.mpr ⟨j⟩)]
  linarith

end
end Theory.ClassicalContinuity
