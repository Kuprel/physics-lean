import math.SpatialExpansion
import math.SourceRecovery

/-!
# Inserting an observable after preparing an arbitrary incoming state

For an arbitrary continuous linear functional, the linear term in
the outgoing amplitude is the pairing with the interaction-picture
field on spacetime. No stationarity of the test vectors is needed.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open SchrodingerMath SchrodingerMath.Series ScatteringResponse MeasureTheory Filter Topology
open scoped ContDiff ENNReal

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : X → H →L[ℂ] H} (F : Stone.Flow H) (P : H →L[ℂ] ℂ) (v : H)

/-- A new covector obtained by one interaction-picture insertion. -/
def insertAt (A : X → H →L[ℂ] H) (t : ℝ) (x : X) : H →L[ℂ] ℂ :=
  P.comp (Interaction.rotate F (fun _ => A x) t)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace H] in
theorem insert_apply (A : X → H →L[ℂ] H) (t : ℝ) (x : X) :
    insertAt F P A t x v = P (F.U (-t) (A x (F.U t v))) := rfl

omit [NormedSpace ℝ X] [CompleteSpace H] in
theorem insert_cont (ha : Continuous A) :
    Continuous (fun q : ℝ × X => insertAt F P A q.1 q.2 v) := by
  have c : Continuous (fun q : ℝ × X => A q.2 (F.U q.1 v)) :=
    (ha.comp continuous_snd).clm_apply ((F.strong v).comp continuous_fst)
  apply P.continuous.comp (f := fun q : ℝ × X => F.U (-q.1) (A q.2 (F.U q.1 v)))
  apply continuous_iff_continuousAt.mpr
  intro p
  let w := A p.2 (F.U p.1 v)
  have u := ((F.strong w).comp continuous_fst.neg).tendsto p
  have d : Tendsto (fun q : ℝ × X => F.U (-q.1) (A q.2 (F.U q.1 v) - w)) (𝓝 p) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [LinearIsometryEquiv.norm_map]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (c.tendsto p)
  simpa only [ContinuousAt, Function.comp_apply, Pi.neg_apply, map_sub, sub_add_cancel,
    zero_add] using d.add u

def matrixTerm (V : ℝ → H →L[ℂ] H) (R : ℝ) (k : ℕ) :=
  P (term (pulse F V) (-R) v k R)

theorem matrix_series {V : ℝ → H →L[ℂ] H} (h : Regular V) {R : ℝ}
    (off : ∀ t, R ≤ |t| → V t = 0) :
    HasFPowerSeriesOnBall (fun z : ℂ => P (out F (z • V) v))
      (FormalMultilinearSeries.ofScalars ℂ (matrixTerm F P v V R)) 0 ∞ := by
  apply entire
  intro z
  have hz : Regular (z • V) := fun y => continuous_const.smul (h y)
  have sil (t : ℝ) (ht : R ≤ |t|) : (z • V) t = 0 := by simp [off t ht]
  rw [at_radius F _ hz sil]
  have e := (series F _ hz v R).mapL P
  simpa only [Function.comp_apply,pulse_scale, term_scale, map_smul, smul_eq_mul,
    matrixTerm, mul_comm (z^_)] using e

variable [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    {J : Source X} {R : ℝ}

theorem inserted (ha : Continuous A) (t : ℝ) :
    P (pulse F (smear J A) t v) =
      -Complex.I * ∫ x, J.val (t,x) * insertAt F P A t x v := by
  let L := (P.comp (Interaction.op F (-t))).comp (ContinuousLinearMap.apply ℂ H (F.U t v))
  have e := L.integral_comp_comm (smear_int J ha t)
  simp only [map_smul,smul_eq_mul] at e
  rw [pulse_apply, map_smul, smul_eq_mul]
  exact congrArg (-Complex.I * ·) e.symm

theorem matrix_first (ha : Continuous A) (hr : 0 < R) (h : Covers J R) :
    matrixTerm F P v (smear J A) R 1 =
      -Complex.I * ∫ t, ∫ x, J.val (t,x) * insertAt F P A t x v := by
  have hc := regular F _ (smear_regular J ha) v
  have hi := (hc.intervalIntegrable (μ := volume) (-R) R).1
  simp only [matrixTerm, term]
  rw [intervalIntegral.integral_of_le (by linarith), ← P.integral_comp_comm hi]
  simp_rw [inserted F P v ha, integral_const_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro t ht
  have d := h t (le_of_not_gt fun hp => ht ⟨(abs_lt.mp hp).1,(abs_lt.mp hp).2.le⟩)
  simp [d]

variable [FiniteDimensional ℝ X]

omit [CompleteSpace H] in
theorem insertion_integral (ha : Continuous A)
    {g : ℝ × X → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    (∫ q, g q • insertAt F P A q.1 q.2 v) =
    ∫ t, ∫ x, (realTest hg hk).val (t,x) * insertAt F P A t x v := by
  have i : Integrable (fun q => g q • insertAt F P A q.1 q.2 v) :=
    (hg.continuous.smul (insert_cont F P v ha)).integrable_of_hasCompactSupport hk.smul_right
  refine (integral_prod _ i).trans ?_
  simp only [realTest, Complex.real_smul]

end
end Theory.SpatialSource
