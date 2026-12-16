import FromAxioms.EntropyBalance
import FromAxioms.SheetCausality

/-!
# Spacelike projection of the covariant entropy bound

Integrate the local balance over transverse labels. A region in the
causal past contributes at most the initial entropy of the swept slice.
The end face and transverse boundary contribute with their outward signs.
Internal flux between generators can cancel in the transverse integral.
-/

namespace FromAxioms.Spacelike
noncomputable section
open MeasureTheory Set Filter NullSlabFlux LightSheets

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The same transverse measure and area density describe the boundary
of the slice and the initial cut. The lengths can vary across rays. -/
structure Sweep (μ : Measure X) where
  B : X → Beam
  L : X → ℝ
  j : X → Current
  length : ∀ y, 0 < L y
  localLaw : ∀ᵐ y ∂μ, (j y).Along (B y) (L y)
  finiteSlice : Integrable (fun y => initial (j y).u (L y)) μ
  finiteProduction : Integrable (fun y => through (j y).production (L y)) μ
  finiteEnd : Integrable (fun y => face (j y).v (L y)) μ
  finiteSide : Integrable (fun y => through (j y).side (L y)) μ
  finiteArea : Integrable (fun y => (j y).area (0,0)) μ

namespace Sweep

variable (D : Sweep μ) {C : Cones X} {r : X → Set ℝ} {G ℏ : ℝ}

def regionEntropy (r : X → Set ℝ) := ∫ y, (D.j y).onSlice (r y) ∂μ
def sliceEntropy := ∫ y, initial (D.j y).u (D.L y) ∂μ
def produced := ∫ y, through (D.j y).production (D.L y) ∂μ
def endFlux := ∫ y, face (D.j y).v (D.L y) ∂μ
def sideFlux := ∫ y, through (D.j y).side (D.L y) ∂μ
def sheetEntropy := ∫ y, (D.B y).entropy (D.L y) ∂μ
def boundaryArea := ∫ y, (D.j y).area (0,0) ∂μ
def finalArea := ∫ y, (D.B y).area (D.L y) ∂μ

/-- No net outward entropy at the end face or the transverse boundary. -/
def NoLeakage := D.endFlux ≤ 0 ∧ D.sideFlux ≤ 0

/-- A sheet closing at zero terminal area, with no extra spacelike cap. -/
def ClosedTip := ∀ᵐ y ∂μ, (D.B y).area (D.L y) = 0

theorem area_eq : (∫ y, (D.B y).area 0 ∂μ) = D.boundaryArea :=
  integral_congr_ae (D.localLaw.mono fun _ h => h.area.symm)

theorem initial_integrable : Integrable (fun y => (D.B y).area 0) μ :=
  D.finiteArea.congr (D.localLaw.mono fun _ h => h.area)

private theorem flux_eq :
    (fun y => (D.B y).entropy (D.L y)) =ᵐ[μ]
      (fun y => initial (D.j y).u (D.L y) + through (D.j y).production (D.L y) -
        face (D.j y).v (D.L y) - through (D.j y).side (D.L y)) := by
  filter_upwards [D.localLaw] with y h
  linarith [h.balance]

theorem sheet_integrable : Integrable (fun y => (D.B y).entropy (D.L y)) μ :=
  (((D.finiteSlice.add D.finiteProduction).sub D.finiteEnd).sub D.finiteSide).congr D.flux_eq.symm

theorem balance :
    D.sliceEntropy + D.produced = D.sheetEntropy + D.endFlux + D.sideFlux := by
  unfold sliceEntropy produced sheetEntropy endFlux sideFlux
  rw [← integral_add D.finiteSlice D.finiteProduction,
    ← integral_add D.sheet_integrable D.finiteEnd]
  refine Eq.trans ?_ (integral_add (D.sheet_integrable.add D.finiteEnd) D.finiteSide)
  exact integral_congr_ae (D.localLaw.mono fun _ h => h.balance)

theorem production_nonneg : 0 ≤ D.produced :=
  integral_nonneg_of_ae (D.localLaw.mono fun _ h => h.produced_nonneg)

theorem no_leakage
    (he : ∀ᵐ y ∂μ, ∀ t ∈ Icc 0 (D.L y), (D.j y).v (t,D.L y) = 0)
    (hs : ∀ᵐ y ∂μ, ∀ x ∈ Icc 0 (D.L y), ∀ t ∈ Icc 0 x, (D.j y).side (t,x) ≤ 0) :
    D.NoLeakage := by
  constructor
  · exact (integral_eq_zero_of_ae ((D.localLaw.and he).mono fun _ h => h.1.end_closed h.2)).le
  · exact integral_nonpos_of_ae ((D.localLaw.and hs).mono fun _ h => h.1.side_nonpos h.2)

theorem region_le_slice (hp : C.Covers D.L r)
    (hr : Integrable (fun y => (D.j y).onSlice (r y)) μ) : D.regionEntropy r ≤ D.sliceEntropy := by
  apply integral_mono_ae hr D.finiteSlice
  filter_upwards [D.localLaw] with y h
  exact h.slice_le (fun x hx => (C.past_iff D.length).mp (hp y x hx))

theorem region_le_sheet (hp : C.Covers D.L r)
    (hr : Integrable (fun y => (D.j y).onSlice (r y)) μ) (hn : D.NoLeakage) :
    D.regionEntropy r ≤ D.sheetEntropy := by
  have h := D.region_le_slice hp hr
  linarith [D.balance, D.production_nonneg, hn.1, hn.2]


/-- Signed correction for an open end or transverse boundary. Positive
production tightens the bound on the earlier entropy. -/
theorem projection_with_boundary (hp : C.Covers D.L r)
    (hr : Integrable (fun y => (D.j y).onSlice (r y)) μ)
    (hG : 0 < G) (hh : 0 < ℏ)
    (hb : ∀ᵐ y ∂μ, (D.B y).Conditions G ℏ (D.L y))
    (hf : Integrable (fun y => (D.B y).area (D.L y)) μ) :
    D.regionEntropy r + D.produced ≤
      (D.boundaryArea - D.finalArea) / (4 * (G * ℏ)) + D.endFlux + D.sideFlux := by
  have h := light_sheet_bound μ D.B D.L hG hh hb D.sheet_integrable D.initial_integrable hf
  rw [D.area_eq] at h
  calc
    _ ≤ D.sliceEntropy + D.produced := add_le_add_left (D.region_le_slice hp hr) _
    _ = _ := D.balance
    _ ≤ _ := add_le_add_left (add_le_add_left h _) _

/-- The spacelike projection also holds for a nonzero terminal area
when every remaining boundary has nonpositive outward flux. -/
theorem projection (hp : C.Covers D.L r)
    (hr : Integrable (fun y => (D.j y).onSlice (r y)) μ) (hn : D.NoLeakage)
    (hG : 0 < G) (hh : 0 < ℏ)
    (hb : ∀ᵐ y ∂μ, (D.B y).Conditions G ℏ (D.L y))
    (hf : Integrable (fun y => (D.B y).area (D.L y)) μ) :
    D.regionEntropy r ≤ (D.boundaryArea - D.finalArea) / (4 * (G * ℏ)) := by
  linarith [D.projection_with_boundary hp hr hG hh hb hf, D.production_nonneg, hn.1, hn.2]

theorem projection_closed (hp : C.Covers D.L r)
    (hr : Integrable (fun y => (D.j y).onSlice (r y)) μ) (hn : D.NoLeakage)
    (hG : 0 < G) (hh : 0 < ℏ)
    (hb : ∀ᵐ y ∂μ, (D.B y).Conditions G ℏ (D.L y)) (ht : D.ClosedTip) :
    D.regionEntropy r ≤ D.boundaryArea / (4 * (G * ℏ)) := by
  have hz : (fun y => (D.B y).area (D.L y)) =ᵐ[μ] fun _ => 0 := ht
  have h := D.projection hp hr hn hG hh hb (integrable_zero _ _ _ |>.congr hz.symm)
  rwa [finalArea, integral_congr_ae hz, integral_zero, sub_zero] at h

end Sweep
end
end FromAxioms.Spacelike
