import math.RecordCrossing

/-!
# Initial records, end flux and opposite sheets

The record structure describes joint weights, without a separate
distinguishability requirement. For a positive finite entropy density
one can construct those weights directly. This observation does not
create operationally distinguishable messages.
-/
namespace Theory.SheetCalibration
noncomputable section
open Set Filter Real MeasureTheory Spacelike LightSheets NullSlabFlux

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  (D : Sweep μ) (r : X → Set ℝ) {W : ℕ}

/-- Normalize the spatial entropy density and split it equally among
the labels. The storage inequality follows from the integrated bound. -/
def localized (positive : 0 < D.regionEntropy r)
    (meas : ∀ y, MeasurableSet (r y)) (nn : ∀ y x, x ∈ r y → 0 ≤ (D.j y).u (0,x))
    (loc : ∀ y, IntegrableOn (fun x => (D.j y).u (0,x)) (r y))
    (finite : Integrable (fun y => (D.j y).onSlice (r y)) μ)
    (hw : 0 < W) (fit : log W ≤ D.regionEntropy r) : D.Record r W where
  weight _ y x := (1 / W / D.regionEntropy r) * (D.j y).u (0,x)
  messages := hw
  measurable := meas
  nonnegative _ y x hx := mul_nonneg (by positivity) (nn y x hx)
  localFinite _ y := (loc y).const_mul _
  finite _ := by
    simp only [integral_const_mul]
    exact finite.const_mul _
  uniform _ := by
    simp only [integral_const_mul]
    exact div_mul_cancel₀ _ positive.ne'
  stored := by
    filter_upwards with y
    intro x hx
    have pos : (0:ℝ) < W := by exact_mod_cast hw
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc
      _ = (log W / D.regionEntropy r) * (D.j y).u (0,x) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (nn y x hx) ((div_le_one positive).mpr fit)
  entropyFinite := finite

theorem record_iff {C : Cones X} (past : C.Covers D.L r)
    (positive : 0 < D.regionEntropy r)
    (meas : ∀ y, MeasurableSet (r y)) (nn : ∀ y x, x ∈ r y → 0 ≤ (D.j y).u (0,x))
    (loc : ∀ y, IntegrableOn (fun x => (D.j y).u (0,x)) (r y))
    (finite : Integrable (fun y => (D.j y).onSlice (r y)) μ) (hw : 0 < W) :
    Nonempty (D.Record r W) ↔ log W ≤ D.regionEntropy r := by
  constructor
  · rintro ⟨rec⟩
    simpa only [AreaCapacity.record_entropy hw] using rec.initial past
  · exact fun fit => ⟨localized D r positive meas nn loc finite hw fit⟩

/-- Suppose that no entropy enters through the end faces. Then the end
flux of one ray cannot be cancelled on a different ray. -/
theorem sealed_iff
    (outward : ∀ᵐ y ∂μ, ∀ t ∈ Icc 0 (D.L y), 0 ≤ (D.j y).v (t,D.L y)) :
    D.NoLeakage ↔ (∀ᵐ y ∂μ, face (D.j y).v (D.L y) = 0) ∧ D.sideFlux ≤ 0 := by
  have nn : 0 ≤ᵐ[μ] (fun y => face (D.j y).v (D.L y)) := by
    filter_upwards [D.localLaw,outward] with y law out
    exact intervalIntegral.integral_nonneg law.length out
  have eq := integral_eq_zero_iff_of_nonneg_ae nn D.finiteEnd
  exact and_congr_left' ⟨fun he => eq.mp (le_antisymm he (integral_nonneg_of_ae nn)),
    fun he => (eq.mpr he).le⟩

/-- A vanishing end area suffices for the end condition. -/
theorem closed (tip : ∀ᵐ y ∂μ, ∀ t ∈ Icc 0 (D.L y), (D.j y).area (t,D.L y) = 0)
    (side : ∀ᵐ y ∂μ, ∀ x ∈ Icc 0 (D.L y), ∀ t ∈ Icc 0 x, (D.j y).side (t,x) ≤ 0) :
    D.NoLeakage := by
  refine D.no_leakage ?_ side
  filter_upwards [tip] with y hy
  intro t ht
  simp [Current.v,hy _ ht]

/-- Under a finite positive rescaling of the null tangent, the
entropy integral and the quadratic focusing budget are unchanged. -/
theorem rescale (a s T L : ℝ) (ha : 0 < a) :
    (a*s)*(L/a) = s*L ∧ (a^2*T)*(L/a)^2 = T*L^2 := by
  constructor <;> field_simp

theorem opposite {A B : Beam} {L : ℝ} (len : 0 ≤ L)
    (matchFlux : ∀ x ∈ Icc 0 L, B.s x * B.area x = A.s (L-x) * A.area (L-x)) :
    A.entropy L = B.entropy L := by
  unfold Beam.entropy
  have eq := intervalIntegral.integral_comp_sub_left
    (a := 0) (b := L) (fun x => A.s x * A.area x) L
  rw [sub_self,sub_zero] at eq
  rw [← eq]
  exact intervalIntegral.integral_congr (by
    rw [uIcc_of_le len]
    intro t ht
    exact (matchFlux t ht).symm)

end
end Theory.SheetCalibration
