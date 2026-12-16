import FromAxioms.RecordCrossing

/-!
# A record crossing a complete sheet and an escaping current

The focusing example closes at π/2. Its longitudinal current has no
outgoing component and gives a nonempty initial record with zero flux
at the starting edge. A second example sends all entropy out of the
end face of a finite slab.
-/

namespace FromAxioms.Spacelike.Example
noncomputable section
open Set MeasureTheory Filter Real AreaCapacity Raychaudhuri LightSheets NullSlabFlux

def length := π / 2

theorem length_pos : 0 < length := by unfold length; positivity

variable {G ℏ : ℝ}

theorem evolution (hG : 0 < G) (hh : 0 < ℏ) :
    (sheetBeam G ℏ).Evolution G ℏ length := by
  have h := sheet_evolution hG hh zero_le_one le_rfl
  refine ⟨length_pos.le, fun _ _ => sheet_symmetries,
    fun _ _ => h.einstein 0 (left_mem_Icc.mpr zero_le_one), ?_, ?_,
    h.twistFree, continuousOn_id.div_const _, fun x _ => (hasDerivAt_id x).div_const _, ?_⟩
  · intro t _
    have hk : (sheetBeam G ℏ).K = fun _ => (1 : Screen) := funext fun _ => sheet_tidal
    rw [hk]
    exact example_bundle t
  · intro t ht
    rw [sheet_area]
    have hcos := Real.cos_pos_of_mem_Ioo (x := t) ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    positivity
  · intro _ _
    exact h.gradient (1 / 2) ⟨by norm_num, by norm_num⟩

def current (G ℏ : ℝ) : Current where
  area z := Real.cos z.2 ^ 2
  density z := z.2 / (2 * (G * ℏ))
  flow _ := 0
  dt _ := 0
  dx _ := 0
  side _ := 0

theorem along (hG : 0 < G) (hh : 0 < ℏ) :
    (current G ℏ).Along (sheetBeam G ℏ) length := by
  constructor
  · exact length_pos.le
  · change Continuous (fun z : ℝ × ℝ => Real.cos z.2 ^ 2 * (z.2 / (2 * (G * ℏ))))
    fun_prop
  · change Continuous (fun z : ℝ × ℝ => Real.cos z.2 ^ 2 * (0 : ℝ))
    fun_prop
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact fun t x => hasDerivAt_const t (Real.cos x ^ 2 * (x / (2 * (G * ℏ))))
  · intro t x
    simp [current, Current.v, hasDerivAt_const]
  · intro x hx t _
    simp [current, Current.u, Current.v]
    exact mul_nonneg (sq_nonneg _) (div_nonneg hx.1 (by positivity))
  · intro x _ t _
    simp [current, Current.production]
  · intro x _
    exact (sheet_area _ _ _).symm
  · intro x _
    simp [current, sheetBeam]


def weight (a : ℝ) : Measure Unit := a.toNNReal • Measure.dirac ()

theorem weighted (a b : ℝ) (ha : 0 ≤ a) : (∫ _y : Unit, b ∂weight a) = a * b := by
  rw [weight, integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def,
    Real.coe_toNNReal _ ha, smul_eq_mul]

def sweep (hG : 0 < G) (hh : 0 < ℏ) (a : ℝ) : Sweep (weight a) where
  B _ := sheetBeam G ℏ
  L _ := length
  j _ := current G ℏ
  length _ := length_pos
  localLaw := ae_of_all _ fun _ => along hG hh
  finiteSlice := by unfold weight; exact integrable_const _
  finiteProduction := by unfold weight; exact integrable_const _
  finiteEnd := by unfold weight; exact integrable_const _
  finiteSide := by unfold weight; exact integrable_const _
  finiteArea := by unfold weight; exact integrable_const _

theorem closed (hG : 0 < G) (hh : 0 < ℏ) (a : ℝ) :
    (sweep hG hh a).ClosedTip ∧ (sweep hG hh a).NoLeakage := by
  refine ⟨ae_of_all _ fun _ => ?_, (sweep hG hh a).no_leakage ?_ ?_⟩
  · change (sheetBeam G ℏ).area length = 0
    rw [sheet_area, length, Real.cos_pi_div_two]
    norm_num
  · exact ae_of_all _ fun _ _ _ => mul_zero _
  · exact ae_of_all _ fun _ _ _ _ _ => le_rfl

theorem initial_pos (hG : 0 < G) (hh : 0 < ℏ) : 0 < initial (current G ℏ).u length := by
  have hu := (along hG hh).time_cont.comp
    (show Continuous fun x : ℝ => ((0 : ℝ),x) from continuous_const.prodMk continuous_id)
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (hu.intervalIntegrable _ _) _ length_pos
  intro x hx
  have hw := Real.cos_pos_of_mem_Ioo (x := x) ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  change 0 < Real.cos x ^ 2 * (x / (2 * (G * ℏ)))
  exact mul_pos (by positivity) (div_pos hx.1 (by positivity))

def whole (_ : Unit) := Icc (0 : ℝ) length

theorem full_integral (G ℏ : ℝ) (y : Unit) :
    (current G ℏ).onSlice (whole y) = initial (current G ℏ).u length := by
  rw [initial, intervalIntegral.integral_of_le length_pos.le, ← integral_Icc_eq_integral_Ioc]
  rfl


/-- The transverse weight grows with W, giving total initial entropy W. -/
def size (G ℏ : ℝ) (W : ℕ) : ℝ := W / initial (current G ℏ).u length

variable {W : ℕ}

def localized (hG : 0 < G) (hh : 0 < ℏ) (hw : 0 < W) :
    (sweep hG hh (size G ℏ W)).Record whole W := by
  have hw' : (0 : ℝ) < W := by exact_mod_cast hw
  have hi := initial_pos hG hh
  have ha : 0 < size G ℏ W := div_pos hw' hi
  let d := fun x => (current G ℏ).u (0,x)
  have hc : Continuous d := (along hG hh).time_cont.comp (continuous_const.prodMk continuous_id)
  refine ⟨fun _ _ x => (W : ℝ)⁻¹ ^ 2 * d x, hw, fun _ => measurableSet_Icc,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i y x hx
    have hp := (along hG hh).future x hx 0 (left_mem_Icc.mpr hx.1)
    exact mul_nonneg (sq_nonneg _) (hp.1.trans hp.2)
  · intro i y
    exact (continuous_const.mul hc).continuousOn.integrableOn_compact isCompact_Icc
  · intro i
    unfold weight whole
    exact integrable_const _
  · intro i
    simp only [integral_const_mul, d]
    change (W : ℝ)⁻¹ ^ 2 * (∫ y : Unit, (current G ℏ).onSlice (whole y) ∂weight (size G ℏ W)) = _
    simp only [full_integral]
    rw [weighted _ _ ha.le, size]
    field_simp
  · apply ae_of_all
    intro y x hx
    have hp := (along hG hh).future x hx 0 (left_mem_Icc.mpr hx.1)
    have hn : 0 ≤ d x := hp.1.trans hp.2
    change (∑ _i : Fin W, log W * ((W : ℝ)⁻¹ ^ 2 * d x)) ≤ d x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have he : log W ≤ W := by linarith [Real.log_le_sub_one_of_pos hw']
    calc
      _ = (log W / W) * d x := by field_simp
      _ ≤ d x := mul_le_of_le_one_left hn ((div_le_one hw').mpr he)
  · unfold weight whole
    exact integrable_const ((current G ℏ).onSlice (Icc 0 length))


/-- For every positive message count, exhibit a closed sweep for which
the initial record crosses and the original area bound applies. -/
theorem complete_record (hG : 0 < G) (hh : 0 < ℏ) (hw : 0 < W) :
    let D := sweep hG hh (size G ℏ W)
    D.ClosedTip ∧ D.NoLeakage ∧ D.boundaryArea = size G ℏ W ∧
    recordEntropy W ≤ D.sheetEntropy ∧ (W : ℝ) ≤ exp (D.boundaryArea / (4 * (G * ℏ))) := by
  intro D
  obtain ⟨ht, hn⟩ := closed hG hh (size G ℏ W)
  have hp : (flatCones Unit).Covers D.L whole :=
    (flatCones Unit).covers_slice D.length
  have R := localized hG hh hw
  refine ⟨ht, hn, ?_, R.crosses hp hn, R.count hp hn hG hh ?_ ?_⟩
  · have ha : 0 < size G ℏ W := div_pos (by exact_mod_cast hw) (initial_pos hG hh)
    change (∫ _ : Unit, Real.cos 0 ^ 2 ∂weight (size G ℏ W)) = _
    rw [weighted _ _ ha.le]
    simp
  · exact ae_of_all _ fun _ => ⟨evolution hG hh, by simp [sweep, sheetBeam],
      (sheet_expansion_zero G ℏ).le⟩
  · exact (integrable_zero _ _ _).congr (EventuallyEq.symm ht)

/-- A constant null current parallel to the sheet exits at x = 1. -/
def escaping : Current := ⟨fun _ => 1, fun _ => 1, fun _ => 1, 0, 0, 0⟩

def flat : Beam := ⟨fun _ => 1, 0, 0, 0, 0, 0⟩

theorem escaping_local : escaping.Along flat 1 := by
  have hc : Continuous (fun _ : ℝ × ℝ => (1 : ℝ) * 1) := continuous_const
  have h0 : Continuous (0 : Profile) := continuous_zero
  refine ⟨zero_le_one, hc, hc, h0, h0, h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t _ => hasDerivAt_const t (1 * 1 : ℝ)
  · exact fun _ x => hasDerivAt_const x (1 * 1 : ℝ)
  · exact fun _ _ _ _ => ⟨by norm_num [Current.v, escaping], le_rfl⟩
  · exact fun _ _ _ _ => by norm_num [Current.production, escaping]
  · intro x _
    simp [flat, escaping, Beam.area]
  · intro x _
    simp [flat, escaping]

theorem leakage_matters :
    initial escaping.u 1 = 1 ∧ face escaping.v 1 = 1 ∧
    flat.entropy 1 = 0 ∧ flat.entropy 1 < initial escaping.u 1 := by
  have he : face escaping.v 1 = 1 := by simp [face, Current.v, escaping]
  have hz : flat.entropy 1 = 0 := by simp [Beam.entropy, flat]
  have hb := escaping_local.balance
  rw [he, hz] at hb
  simp [through, Current.production, escaping] at hb
  change initial escaping.u 1 = 1 at hb
  exact ⟨hb, he, hz, by rw [hz, hb]; norm_num⟩

end
end FromAxioms.Spacelike.Example
