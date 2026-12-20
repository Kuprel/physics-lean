import math.ResponseSecond
import math.SourceRecovery

/-!
# Excitation by a real spacetime test

The first-order vector is tested against any final state. For a
stationary input the transition amplitude is the ordinary spacetime
integral of a matrix element of the free evolution.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open ScatteringResponse MeasureTheory SchrodingerMath.Series
open scoped InnerProductSpace ComplexConjugate ContDiff
variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : X → H →L[ℂ] H} {g : ℝ × X → ℝ}

theorem real_symmetric (ha : Continuous A) (hs : ∀ q x y, ⟪A q x,y⟫_ℂ = ⟪x,A q y⟫_ℂ)
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (t : ℝ) :
    (smear (realTest hg hk) A t).toLinearMap.IsSymmetric := by
  let J := realTest hg hk
  have i (u : H) : Integrable (fun q => J.val (t,q) • A q u) := by
    simpa only [ContinuousLinearMap.apply_apply,smul_apply] using
      (ContinuousLinearMap.apply ℂ H u).integrable_comp (smear_int J ha t)
  intro x y
  change ⟪smear J A t x,y⟫_ℂ = ⟪x,smear J A t y⟫_ℂ
  rw [smear_apply J ha,smear_apply J ha,← inner_conj_symm,← integral_inner (i x),
    ← integral_conj,← integral_inner (i y)]
  simp only [inner_conj_symm,map_mul,inner_smul_right,hs,J,realTest,Complex.conj_ofReal]

def line (F : Stone.Flow H) (A : X → H →L[ℂ] H) (v w : H) (q : ℝ × X) :=
  ⟪F.U q.1 w,A q.2 v⟫_ℂ

omit [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
  [CompleteSpace H] in
theorem line_cont (F : Stone.Flow H) (ha : Continuous A) (v w : H) : Continuous (line F A v w) :=
  ((F.strong w).comp continuous_fst).inner ((ha.comp continuous_snd).clm_apply continuous_const)

variable [FiniteDimensional ℝ X]

theorem linear_read (F : Stone.Flow H) (ha : Continuous A) {v : H} (hv : ∀ t, F.U t v = v)
    (w : H) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    {R : ℝ} (hr : 0 < R) (h : Covers (realTest hg hk) R) :
    ⟪w,linearTerm F (smear (realTest hg hk) A) v R⟫_ℂ =
      -Complex.I * ∫ q, g q • line F A v w q := by
  let J := realTest hg hk
  have hi : Integrable (fun q => g q • line F A v w q) :=
    (hg.continuous.smul (line_cont F ha v w)).integrable_of_hasCompactSupport hk.smul_right
  have hc := regular F (smear J A) (smear_regular J ha) v
  have it := (hc.intervalIntegrable (μ := volume) (-R) R).1
  have eq (t : ℝ) : ⟪w,pulse F (smear J A) t v⟫_ℂ =
      -Complex.I * ∫ x, g (t,x) • line F A v w (t,x) := by
    have s := (ContinuousLinearMap.apply ℂ H v).integrable_comp (smear_int J ha t)
    simp only [ContinuousLinearMap.apply_apply,smul_apply] at s
    rw [pulse_apply,hv,inner_smul_right,Stone.move,neg_neg,smear_apply J ha,← integral_inner s]
    simp only [J,realTest,line,inner_smul_right,Complex.real_smul]
  change ⟪w,linearTerm F (smear J A) v R⟫_ℂ = _
  simp only [linearTerm,term]
  rw [intervalIntegral.integral_of_le (by linarith),← integral_inner it,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [eq,integral_const_mul]
    exact congrArg (fun z => -Complex.I * z) (integral_prod _ hi).symm
  intro t ht
  have e : R ≤ |t| := le_of_not_gt fun hp => ht ⟨(abs_lt.mp hp).1,(abs_lt.mp hp).2.le⟩
  rw [pulse_off F _ (smear_off J A h) t e,zero_apply,inner_zero_right]

end
end Theory.SpatialSource
