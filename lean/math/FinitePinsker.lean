import math.ClassicalContinuity

/-!
# Pinsker's inequality for finite probability laws

All logarithms are natural. A scalar estimate with denominator a + 2b
retains the factor two after summation. It applies to zero probabilities
without modifying the logarithm or requiring full support.
-/
namespace Theory.FinitePinsker
noncomputable section
open Real Set InformationTheory ClassicalContinuity

private def gap (x : ℝ) := klFun x - 3 * (x-1)^2 / (2 * (x+2))
private def slope (x : ℝ) := log x - 3/2 + 27 / (2 * (x+2)^2)

private theorem gap_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt gap (slope x) x := by
  have h := (hasDerivAt_klFun hx.ne').sub
    (((((hasDerivAt_id' x).sub_const 1).pow 2).const_mul 3).div
      (((hasDerivAt_id' x).add_const 2).const_mul 2) (by positivity))
  convert h using 1 <;> try rfl
  unfold slope
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem slope_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt slope ((x-1)^2 * (x+8) / (x * (x+2)^3)) x := by
  have h := ((Real.hasDerivAt_log hx.ne').sub_const (3/2)).add
    ((hasDerivAt_const x (27:ℝ)).div
      ((((hasDerivAt_id' x).add_const 2).pow 2).const_mul 2) (by change 2 * (x+2)^2 ≠ 0; positivity))
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem increasing : MonotoneOn slope (Ioi 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun _ h => (slope_deriv h).continuousAt.continuousWithinAt)
    (fun _ h => (slope_deriv (interior_subset h)).hasDerivWithinAt)
    (fun x h => by have hx : 0 < x := interior_subset h; positivity)

private theorem scalar {x : ℝ} (hx : 0 ≤ x) :
    3 * (x-1)^2 ≤ 2 * (x+2) * klFun x := by
  have hc : ContinuousOn gap (Ici 0) :=
    continuous_klFun.continuousOn.sub
      ((continuous_const.mul ((continuous_id'.sub continuous_const).pow 2)).continuousOn.div
        (continuous_const.mul (continuous_id'.add continuous_const)).continuousOn
        (fun z hz => by have : 0 ≤ z := hz; positivity))
  have s : slope 1 = 0 := by norm_num [slope]
  have g : gap 1 = 0 := by norm_num [gap,klFun_one]
  have best : gap 1 ≤ gap x := by
    rcases le_total x 1 with h|h
    · have left : AntitoneOn gap (Icc 0 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (hc.mono Icc_subset_Ici_self) (f' := slope) ?_ ?_
        · rw [interior_Icc]
          exact fun _ hu => (gap_deriv hu.1).hasDerivWithinAt
        rw [interior_Icc]
        exact fun _ hu => (increasing hu.1 (show (1:ℝ) ∈ Ioi 0 by simp) hu.2.le).trans_eq s
      exact left ⟨hx,h⟩ ⟨zero_le_one,le_rfl⟩ h
    · have right : MonotoneOn gap (Ici 1) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
          (hc.mono (Ici_subset_Ici.mpr zero_le_one)) (f' := slope) ?_ ?_
        · exact fun _ hu => (gap_deriv (zero_lt_one.trans_le (interior_subset hu))).hasDerivWithinAt
        exact fun _ hu => s.ge.trans (increasing (show (1:ℝ) ∈ Ioi 0 by simp)
          (zero_lt_one.trans_le (interior_subset hu)) (interior_subset hu))
      exact right (show (1:ℝ) ∈ Ici 1 by simp) h h
  rw [g,gap,sub_nonneg,div_le_iff₀' (by positivity)] at best
  exact best

def loss (a b : ℝ) := a * (log a - log b) + b - a

theorem term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ac : 0 < a → 0 < b) :
    0 ≤ loss a b ∧ |a - b|^2 ≤ ((a + 2*b)/3) * (2 * loss a b) := by
  by_cases z : b = 0
  · have : a = 0 := ha.antisymm' (not_lt.mp (fun h => (ac h).ne' z))
    simp [z,this,loss]
  have bp := hb.lt_of_ne (Ne.symm z)
  have scale : loss a b = b * klFun (a/b) := by
    by_cases e : a = 0
    · simp [e,loss,klFun_zero]
    rw [loss,klFun_apply,log_div e z]
    field_simp
  rw [scale,sq_abs]
  refine ⟨mul_nonneg hb (klFun_nonneg (div_nonneg ha hb)),?_⟩
  have h := mul_le_mul_of_nonneg_left (scalar (div_nonneg ha hb)) (sq_nonneg b)
  field_simp at h
  linarith

variable {X : Type*} [Fintype X] {p q : X → ℝ}

theorem pinsker (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (tp : ∑ x, p x = 1) (tq : ∑ x, q x = 1)
    (ac : ∀ x, 0 < p x → 0 < q x) :
    2 * (variation p q)^2 ≤ ∑ x, p x * (log (p x) - log (q x)) := by
  have each (x : X) := term (hp x) (hq x) (ac x)
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => |p x - q x|) (f := fun x => (p x + 2*q x)/3)
    (g := fun x => 2 * loss (p x) (q x))
    (fun i _ => by have := hp i; have := hq i; positivity)
    (fun i _ => mul_nonneg (by norm_num) (each i).1) (fun i _ => (each i).2)
  have tv : ∑ i, |p i - q i| = 2 * variation p q := by
    rw [two_mul,← variation_swap tp tq]
    conv_rhs => rhs; rw [variation_swap tp tq]
    rw [variation,variation,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (q i) (p i) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h),zero_add]
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h),add_zero,neg_sub]
  rw [tv,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,tp,tq,
    ← Finset.mul_sum] at cs
  simp only [loss,Finset.sum_sub_distrib,Finset.sum_add_distrib,tp,tq] at cs
  linarith

end
end Theory.FinitePinsker
