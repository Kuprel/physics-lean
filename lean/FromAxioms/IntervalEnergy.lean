import FromAxioms.Stone

/-!
# A countable sequence of energy tests

Use the imaginary part of the integrated autocorrelation on intervals
of length 1/(n+1). Its sign tests the energy of a time-averaged state.
For every strongly continuous unitary time group, these tests on any
dense family are equivalent to nonnegative energy on the full derivative
domain. The input vectors need not be differentiable.
-/
namespace FromAxioms.IntervalEnergy
open Stone Filter Topology Complex MeasureTheory
noncomputable section

def delay (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

def readings (f : ℝ → ℂ) := ∀ n, 0 ≤ (∫ t in (0:ℝ)..delay n, f t).im

theorem small : Tendsto delay atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
  exact Eventually.of_forall fun n => (show delay n ≠ 0 by unfold delay; positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Flow E)

def energy (x : E) (t : ℝ) :=
  (inner ℂ (primitive F x t) (I • (F.U t x - x))).re

omit [CompleteSpace E] in
theorem estimate (t : ℝ) : Continuous fun x => primitive F x t := by
  have h : LipschitzWith ⟨|t|, abs_nonneg _⟩ (fun x => primitive F x t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,primitive,primitive,← intervalIntegral.integral_sub
      ((F.strong x).intervalIntegrable _ _) ((F.strong y).intervalIntegrable _ _)]
    change _ ≤ |t| * dist x y
    conv_rhs => rw [mul_comm,← sub_zero t]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r _
    rw [← dist_eq_norm,(F.U r).isometry.dist_eq]
  exact h.continuous

omit [CompleteSpace E] in
theorem continuous (t : ℝ) : Continuous fun x => energy F x t :=
  Complex.continuous_re.comp ((estimate F t).inner
    (continuous_const.smul ((F.U t).continuous.sub continuous_id)))

/-- Translation of a history uses the opposite sign from evolution of
a state. This fixes the sign of the measured imaginary part. -/
theorem identity (x : E) (t : ℝ) :
    energy F x t = 2 * (∫ r in (0:ℝ)..t, inner ℂ x (F.U (-r) x)).im := by
  have hint : (∫ r in (0:ℝ)..t, inner ℂ x (F.U (-r) x)) =
      inner ℂ (primitive F x t) x := by
    rw [intervalIntegral.integral_comp_neg (fun r => inner ℂ x (F.U r x)),neg_zero,
      intervalIntegral.integral_symm]
    have h := (innerSL ℂ x).intervalIntegral_comp_comm ((F.strong x).intervalIntegrable
      (μ := volume) 0 (-t))
    change (∫ r in (0:ℝ)..(-t), inner ℂ x (F.U r x)) = inner ℂ x (primitive F x (-t)) at h
    rw [h,move_primitive,neg_neg]
  have hz : primitive F x 0 = 0 := by simp [primitive]
  have ht : inner ℂ (primitive F x t) (F.U t x) =
      (starRingEnd ℂ) (inner ℂ (primitive F x t) x) := by
    rw [inner_conj_symm,Stone.move,slide,neg_add_cancel,hz,zero_sub,inner_neg_left,
      ← move_primitive,neg_neg]
  rw [energy,inner_smul_right,inner_sub_right,ht,hint,Complex.I_mul_re,sub_im,conj_im]
  ring

theorem recover (x : (generator F).domain) :
    Tendsto (fun n => (delay n)⁻¹ * ((delay n)⁻¹ * energy F x.val (delay n)))
      atTop (𝓝 (inner ℂ x.val (generator F x)).re) := by
  have h₁ : Tendsto (fun n => (delay n)⁻¹ • primitive F x.val (delay n))
      atTop (𝓝 x.val) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (fundamental F x.val 0)).comp small
    have hz : primitive F x.val 0 = 0 := by simp [primitive]
    simpa only [Function.comp_def,F.zero,zero_add,hz,sub_zero] using h
  have h₂ : Tendsto (fun n => (delay n)⁻¹ • (I • (F.U (delay n) x.val - x.val)))
      atTop (𝓝 (generator F x)) := by
    have h := ((hasDerivAt_iff_tendsto_slope_zero.mp (Stone.at_zero F x)).comp small).const_smul I
    simp only [Function.comp_def,zero_add,F.zero,smul_smul,mul_neg,I_mul_I,
      neg_neg,one_smul] at h
    simpa only [smul_comm I] using h
  have h := (Complex.continuous_re.tendsto _).comp (h₁.inner (𝕜 := ℂ) h₂)
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [Function.comp_apply,energy]
  rw [inner_smul_left_eq_smul,inner_smul_right_eq_smul,Complex.smul_re,
    Complex.smul_re,smul_eq_mul,smul_eq_mul]

/-- The test is equivalent to the vacuum energy floor, including when
the laboratory vectors themselves have no energy expectation. -/
theorem iff_floor {A : Type*} (j : A → E) (dense : DenseRange j) :
    (∀ a, readings (fun r => inner ℂ (j a) (F.U (-r) (j a)))) ↔
      ∀ x : (generator F).domain, 0 ≤ (inner ℂ x.val (generator F x)).re := by
  constructor
  · intro h x
    have he (y : E) (n : ℕ) : 0 ≤ energy F y (delay n) := by
      refine dense.induction_on y (isClosed_le continuous_const (continuous F (delay n))) ?_
      intro a
      rw [identity]
      exact mul_nonneg (by norm_num) (h a n)
    refine ge_of_tendsto (recover F x) (Eventually.of_forall fun n => ?_)
    have hn : 0 ≤ (delay n)⁻¹ := by unfold delay; positivity
    exact mul_nonneg hn (mul_nonneg hn (he _ n))
  · intro h a n
    have he := h (test F (j a) (delay n))
    rw [generator_test] at he
    change 0 ≤ energy F (j a) (delay n) at he
    rw [identity] at he
    exact nonneg_of_mul_nonneg_right he (by norm_num)

end
end FromAxioms.IntervalEnergy
