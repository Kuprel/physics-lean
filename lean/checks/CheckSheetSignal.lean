import math.SheetSignal
import math.SignalBudget
import physics.ResetGlobal

/-!
# Scope of the noisy light-sheet claim

Check that received information can exceed the area loss in entropy
units for two kinds of sender. SheetSignal uses
incoming packets with tails. ResetGlobal uses a normalized mode
confined to the sheet. A single vacuum and two local resets determine
both the detector statistics and the source of the focusing equation.

In the Lean directory, run `lake build math.SheetSignal math.SignalBudget math.ResetGlobal`
and then `lake env lean checks/CheckSheetSignal.lean`.
-/

namespace SheetSignalCheck
open Theory.NullFermion
theorem target_fails {G ℏ : ℝ} (hg : 0 < G) (hh : 0 < ℏ) :
    ∃ (D : Setup) (δ : ℝ), 0 < δ ∧
      Theory.NullSlab.Sheet G ℏ (MeasureTheory.Measure.dirac ()) (fun _ => pencil D ℏ δ) ∧
      0 < ε D ∧ ε D < 1/2 ∧
      loss (MeasureTheory.Measure.dirac ()) D ℏ δ / (4*G*ℏ) < received D := by
  obtain ⟨D,δ,hd,_,_,_,hs,_,_,_,he,he',_,hu⟩ :=
    counterexample (MeasureTheory.Measure.dirac ()) hg hh (show (0:ℝ) < 1 from one_pos)
  exact ⟨D,δ,hd,hs,he,he',hu⟩

#print axioms target_fails
#print axioms Theory.NullFermion.smearing
#print axioms Theory.NullFermion.counterexample
#print axioms Theory.NullFermion.stress_zero
#print axioms Theory.NullSlab.corrected_readout
#print axioms Theory.NullSlab.unital_readout

end SheetSignalCheck

namespace LocalResetCheck
open Theory.LocalReset

theorem local_target_fails {ℏ η : ℝ} (hh : 0 < ℏ) (he : 0 < η) :
    ∃ R G, GlobalExperiment (MeasureTheory.Measure.dirac ()) G ℏ R η ∧
      actualError (orbital R) = 1/4 ∧
      fieldLoss (MeasureTheory.Measure.dirac ()) G ℏ R / (4*G*ℏ) < actualInfo (orbital R) := by
  obtain ⟨R,G,h⟩ := continuum_counterexample (MeasureTheory.Measure.dirac ()) hh he
  exact ⟨R,G,h,h.error,h.violation.2⟩

#print axioms local_target_fails
#print axioms Theory.LocalReset.continuum_counterexample
#print axioms Theory.LocalReset.Family.full_vacuum
#print axioms Theory.LocalReset.exterior
#print axioms Theory.LocalReset.physical_counterexample
#print axioms Theory.LocalReset.simultaneous
#print axioms Theory.LocalReset.sourced
#print axioms Theory.LocalReset.kernel
#print axioms Theory.LocalReset.regulated
#print axioms Theory.LocalReset.affine_vacuum
#print axioms Theory.LocalReset.dilation
#print axioms Theory.LocalReset.counterexample

end LocalResetCheck
