import FromAxioms.SpacelikeProjection
import FromAxioms.AreaCapacity

/-!
# Transporting an initially localized classical record

A uniform message contributes log W nats. The location of the record
can depend on the message. The initial entropy current must include this
local contribution. No assumption compares the record with the entropy
of the null sheet.
-/

namespace FromAxioms.Spacelike.Sweep
noncomputable section
open MeasureTheory Filter Set Real AreaCapacity LightSheets Raychaudhuri

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {D : Sweep μ}
  {C : Cones X} {r : X → Set ℝ} {G ℏ : ℝ} {W : ℕ}

/-- Joint weights of message and position on the initial slice. Each
message has probability 1/W after integrating over its possible locations. -/
structure Record (D : Sweep μ) (r : X → Set ℝ) (W : ℕ) where
  weight : Fin W → X → ℝ → ℝ
  messages : 0 < W
  measurable : ∀ y, MeasurableSet (r y)
  nonnegative : ∀ i y x, x ∈ r y → 0 ≤ weight i y x
  localFinite : ∀ i y, IntegrableOn (weight i y) (r y)
  finite : ∀ i, Integrable (fun y => ∫ x in r y, weight i y x) μ
  uniform : ∀ i, (∫ y, ∫ x in r y, weight i y x ∂volume ∂μ) = 1 / (W : ℝ)
  stored : ∀ᵐ y ∂μ, ∀ x ∈ r y,
    (∑ i, log W * weight i y x) ≤ (D.j y).u (0,x)
  entropyFinite : Integrable (fun y => (D.j y).onSlice (r y)) μ

theorem Record.initial (R : D.Record r W) (hp : C.Covers D.L r) :
    recordEntropy W ≤ D.regionEntropy r := by
  let f := fun i y => log W * ∫ x in r y, R.weight i y x
  have hf (i : Fin W) : Integrable (f i) μ := (R.finite i).const_mul _
  have he : (∫ y, ∑ i, f i y ∂μ) = recordEntropy W := by
    rw [integral_finsetSum _ (fun i _ => hf i), record_entropy R.messages]
    have hw : (W : ℝ) ≠ 0 := by exact_mod_cast R.messages.ne'
    simp only [f, integral_const_mul, R.uniform, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [← he]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hf i)) R.entropyFinite ?_
  filter_upwards [R.stored, D.localLaw] with y hs h
  have hu : Continuous (fun x => (D.j y).u (0,x)) :=
    h.time_cont.comp (continuous_const.prodMk continuous_id)
  have hsub : r y ⊆ Icc 0 (D.L y) := fun _ hx => (C.past_iff D.length).mp (hp _ _ hx)
  have hj : IntegrableOn (fun x => (D.j y).u (0,x)) (r y) volume :=
    (hu.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub
  let g := fun i x => log W * R.weight i y x
  have hg (i : Fin W) : Integrable (g i) (volume.restrict (r y)) := (R.localFinite i y).const_mul _
  have hle := setIntegral_mono_on (integrable_finsetSum _ (fun i _ => hg i)) hj (R.measurable y) hs
  rw [integral_finsetSum _ (fun i _ => hg i)] at hle
  simpa only [f, g, Current.onSlice, integral_const_mul] using hle


theorem Record.crosses (R : D.Record r W) (hp : C.Covers D.L r) (hn : D.NoLeakage) :
    recordEntropy W ≤ D.sheetEntropy :=
  (R.initial hp).trans (D.region_le_sheet hp R.entropyFinite hn)

/-- Count even with a residual boundary flux. The initial and final
areas both refer to this same sweep. -/
theorem Record.count_with_boundary (R : D.Record r W) (hp : C.Covers D.L r)
    (hG : 0 < G) (hh : 0 < ℏ)
    (hb : ∀ᵐ y ∂μ, (D.B y).Conditions G ℏ (D.L y))
    (hf : Integrable (fun y => (D.B y).area (D.L y)) μ) :
    (W : ℝ) ≤ exp ((D.boundaryArea - D.finalArea) / (4 * (G * ℏ)) +
      D.endFlux + D.sideFlux - D.produced) := by
  apply count_of_entropy_le
  exact (R.initial hp).trans
    (le_sub_iff_add_le.mpr (D.projection_with_boundary hp R.entropyFinite hG hh hb hf))

/-- Construct the original empty-cut crossing witness. The comparison
with the sheet entropy is a consequence of transport. -/
def Record.crossing (R : D.Record r W) (hp : C.Covers D.L r) (hn : D.NoLeakage)
    (hb : ∀ᵐ y ∂μ, (D.B y).Evolution G ℏ (D.L y) ∧
      (D.B y).s 0 = 0 ∧ expansion (D.B y).J (D.B y).V 0 ≤ 0)
    (hf : Integrable (fun y => (D.B y).area (D.L y)) μ) :
    Crossing G ℏ D.boundaryArea W where
  X := X
  μ := μ
  B := D.B
  L := D.L
  rays := hb.mono fun y h => ⟨h.1, D.length y, h.2⟩
  hs := D.sheet_integrable
  ha := D.initial_integrable
  hb := hf
  area := D.area_eq
  through := R.crosses hp hn

theorem Record.count (R : D.Record r W) (hp : C.Covers D.L r) (hn : D.NoLeakage)
    (hG : 0 < G) (hh : 0 < ℏ)
    (hb : ∀ᵐ y ∂μ, (D.B y).Evolution G ℏ (D.L y) ∧
      (D.B y).s 0 = 0 ∧ expansion (D.B y).J (D.B y).V 0 ≤ 0)
    (hf : Integrable (fun y => (D.B y).area (D.L y)) μ) :
    (W : ℝ) ≤ exp (D.boundaryArea / (4 * (G * ℏ))) :=
  count_from_light_sheet hG hh (R.crossing hp hn hb hf)

end
end FromAxioms.Spacelike.Sweep
