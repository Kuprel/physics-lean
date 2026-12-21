import math.MassProfile

/-!
# A growing test for masses below a proposed threshold

Multiplying a scalar correlation by exp(mt) t^(3/2) restores the
positive-mass pole to order one. The exact profile can still be as
small as a constant times 1/√t near zero mass. A square-root growth
test detects the full open interval below the threshold, including
a massless contribution.
-/
namespace Theory.MassProfile
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter MassLaplace

def step (n : ℕ) := ((n:ℝ)+1)⁻¹
def term (m : ℝ) (n : ℕ) (x : ℝ) := weight m n x * profile x (step n)
def scaled (μ : Measure ℝ) (m : ℝ) (n : ℕ) := ∫ x, term m n x ∂μ

def light (m x : ℝ) := max (m-x) 0 * profile 0 1

variable {μ : Measure ℝ} {m x C : ℝ}

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
theorem step_le (n : ℕ) : step n ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
theorem step_zero : step 0 = 1 := by simp [step]

theorem term_pos (m : ℝ) (n : ℕ) (x : ℝ) : 0 < term m n x :=
  mul_pos (Real.exp_pos _) (pos (step_pos _).le (step_le _) (.inl (step_pos _)))

theorem term_le (a : m ≤ x) (n : ℕ) : term m n x ≤ term m 0 x := by
  rw [term,term,step_zero]
  exact mul_le_mul (dominated a n) (monotone _ (step_le n) le_rfl)
    (nonneg _ _) (Real.exp_pos _).le

theorem light_nonneg (m x : ℝ) : 0 ≤ light m x :=
  mul_nonneg (le_max_right _ _) (nonneg _ _)

theorem light_bound (m x : ℝ) (n : ℕ) :
    Real.sqrt (n+1:ℝ) * light m x ≤ term m n x := by
  have a : (n+1:ℝ)*max (m-x) 0 ≤ weight m n x := by
    rw [weight]
    rcases le_total m x with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
      exact (Real.exp_pos _).le
    rw [max_eq_left (sub_nonneg.mpr h),mul_comm]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have v := mul_le_mul a (floor_value x (step_pos n).le (step_le n))
    (mul_nonneg (Real.sqrt_nonneg _) (nonneg _ _)) (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) v
  rw [light,step,Real.sqrt_inv]
  have p : 0 < (n+1:ℝ) := by positivity
  have q := Real.sqrt_pos.mpr p
  field_simp
  rw [Real.sq_sqrt p.le]

def finite (μ : Measure ℝ) := ∀ n, Integrable (term 0 n) μ

theorem finite.integral (h : finite μ) (m : ℝ) (n : ℕ) : Integrable (term m n) μ := by
  refine ((h n).const_mul (Real.exp (m*(n+1:ℝ)))).congr ?_
  filter_upwards with x
  simp only [term,weight,← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem finite.restrict (h : finite μ) (s : Set ℝ) : finite (μ.restrict s) :=
  fun n => (h n).restrict

theorem growth (h : finite μ) (m : ℝ) :
    Integrable (light m) μ ∧ ∀ n : ℕ, Real.sqrt (n+1:ℝ) * (∫ x, light m x ∂μ) ≤ scaled μ m n := by
  have g : Integrable (light m) μ := by
    apply (h.integral m 0).mono' (by unfold light; fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (light_nonneg m x)]
    simpa using light_bound m x 0
  refine ⟨g,fun n => ?_⟩
  rw [← integral_const_mul]
  exact integral_mono (g.const_mul _) (h.integral m n) fun x => light_bound m x n

theorem edge (h : finite μ) (b : ∃ᶠ n in atTop, scaled μ m n ≤ C) :
    μ (Iio m) = 0 := by
  obtain ⟨g,e⟩ := growth h m
  have d : (∫ x, light m x ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg (light_nonneg m))
    by_contra! p
    have r : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have v := (Real.tendsto_sqrt_atTop.comp r).atTop_mul_const p
    obtain ⟨n,l,k⟩ := (b.and_eventually (v.eventually (eventually_gt_atTop C))).exists
    exact k.not_ge ((e n).trans l)
  apply supported.mpr
  filter_upwards [(integral_eq_zero_iff_of_nonneg (light_nonneg m) g).mp d] with x q
  change light m x = 0 at q
  by_contra! f
  have a : 0 < profile 0 1 := pos zero_le_one le_rfl (.inl zero_lt_one)
  exact (mul_pos ((sub_pos.mpr f).trans_le (le_max_left _ _)) a).ne' q

end
end Theory.MassProfile
