import math.StorageReadings
import math.ShellReadings
import math.EntropySignals

/-! # Local registers and the entropy cost of capture -/
namespace Theory
noncomputable section
open Set Real Spacelike MeasureTheory

namespace StorageReadings
variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  {D : Sweep (Measure.count (α := X))} {r : X → Set ℝ} {W : ℕ}

omit [Fintype X] [MeasurableSingletonClass X] in
theorem cells_measurable (cells : FiniteCells D r) (y : X) : MeasurableSet (r y) := by
  obtain ⟨n,a,b,e,_⟩ := cells y
  rw [e]
  exact MeasurableSet.iUnion fun _ => measurableSet_Icc

omit [Fintype X] [MeasurableSingletonClass X] in
theorem cells_bounded (cells : FiniteCells D r) (y : X) : r y ⊆ Icc 0 (D.L y) := by
  obtain ⟨n,a,b,e,ends⟩ := cells y
  rw [e]
  intro x hx
  obtain ⟨i,lo,hi⟩ := mem_iUnion.mp hx
  exact ⟨(ends i).1.trans lo,hi.trans (ends i).2⟩

/-- Bounded measurable sections suffice, including countable unions of cells. -/
theorem localized_of_register (C : Cones X) (R : Register W)
    (sub : ∀ y, r y ⊆ Icc 0 (D.L y)) (meas : ∀ y, MeasurableSet (r y))
    (read : D.regionEntropy r = entropy R) :
    C.Covers D.L r ∧ 0 < D.regionEntropy r ∧ log W ≤ D.regionEntropy r ∧
    (∀ y, MeasurableSet (r y)) ∧
    (∀ y x, x ∈ r y → 0 ≤ (D.j y).u (0,x)) ∧
    (∀ y, IntegrableOn (fun x => (D.j y).u (0,x)) (r y)) ∧
    Integrable (fun y => (D.j y).onSlice (r y)) Measure.count ∧
    Nonempty (D.Record r W) := by
  have past : C.Covers D.L r :=
    fun y x hx => (C.past_iff D.length).mpr (sub y hx)
  have pos : 0 < D.regionEntropy r := (positive R).trans_eq read.symm
  have fit : log W ≤ D.regionEntropy r := (bound R).trans_eq read.symm
  have law := Measure.ae_count_iff.mp D.localLaw
  have nn (y : X) (x : ℝ) (hx : x ∈ r y) : 0 ≤ (D.j y).u (0,x) := by
    have h := (law y).future x (sub y hx) 0 (left_mem_Icc.mpr (sub y hx).1)
    exact h.1.trans h.2
  have loc (y : X) : IntegrableOn (fun x => (D.j y).u (0,x)) (r y) := by
    have cont : Continuous (fun x => (D.j y).u (0,x)) :=
      (law y).time_cont.comp (continuous_const.prodMk continuous_id)
    exact (cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set (sub y)
  exact ⟨past,pos,fit,meas,nn,loc,Integrable.of_finite,
    ⟨SheetCalibration.localized D r pos meas nn loc Integrable.of_finite R.messages fit⟩⟩

end StorageReadings

open AreaCapacity Filter Topology EntropyReadings

/-- Finite relative entropy tests give the heat law even if only the
differences have measured limits. -/
theorem heat_of_gaps {R : Region} {G ℏ : ℝ} (hG : 0 < G) (hh : 0 < ℏ)
    (test : ∀ M (p : Transfer M), R.available M p → ∀ m ∈ Ioo 0 M,
      ∃ b : ℝ → ℝ, Tendsto b (𝓝[>] 0) (𝓝 ((hawking G ℏ m)⁻¹)) ∧
        ∀ᶠ h in 𝓝[>] (0 : ℝ),
          SealedReadings.productionTest (h*b h - (p.entropy (m+h) - p.entropy m))) :
    HeatLaw R G ℏ := by
  intro M p available m hm
  obtain ⟨b,lim,gaps⟩ := test M p available m hm
  have h := rate_of_gaps (p.smooth m hm).hasDerivAt lim gaps
  have pos := hawking_pos hG hh hm.1
  exact (mul_le_mul_of_nonneg_left h pos.le).trans_eq (mul_inv_cancel₀ pos.ne')

end
end Theory
