import FromAxioms.SheetSignal
import FromAxioms.SignalBudget
import FromAxioms.ResetGlobal
import UnsolvedTargets

/-!
# Scope of the noisy light-sheet claim

Check the same target with two kinds of sender. SheetSignal uses
incoming packets with tails. ResetGlobal uses a normalized mode
confined to the sheet. A single vacuum and two local resets determine
both the detector statistics and the source of the focusing equation.

In the Lean directory, after building the imported FromAxioms modules,
compile the targets with `lake env lean -o .lake/build/lib/lean/UnsolvedTargets.olean UnsolvedTargets.lean`
and run `lake env lean CheckSheetSignal.lean`.
-/

namespace SheetSignalCheck
open FromAxioms.NullFermion
theorem target_fails {G ℏ : ℝ} (hg : 0 < G) (hh : 0 < ℏ) :
    ∃ (D : Setup) (δ : ℝ), 0 < δ ∧
      FromAxioms.NullSlab.Sheet G ℏ (MeasureTheory.Measure.dirac ()) (fun _ => pencil D ℏ δ) ∧
      ¬ UnsolvedTargets.imperfectDecoding 2 (ε D) (received D)
        (loss (MeasureTheory.Measure.dirac ()) D ℏ δ) G ℏ := by
  obtain ⟨D,δ,hd,_,_,_,hs,_,_,_,he,he',_,hu⟩ :=
    counterexample (MeasureTheory.Measure.dirac ()) hg hh (show (0:ℝ) < 1 from one_pos)
  exact ⟨D,δ,hd,hs,fun h => hu.not_ge (h le_rfl ⟨he.le,by linarith⟩ hg hh).2⟩

#print axioms target_fails
#print axioms FromAxioms.NullFermion.smearing
#print axioms FromAxioms.NullFermion.counterexample
#print axioms FromAxioms.NullFermion.stress_zero
#print axioms FromAxioms.NullSlab.corrected_readout
#print axioms FromAxioms.NullSlab.unital_readout

end SheetSignalCheck

namespace LocalResetCheck
open FromAxioms.LocalReset

theorem local_target_fails {ℏ η : ℝ} (hh : 0 < ℏ) (he : 0 < η) :
    ∃ R G, GlobalExperiment (MeasureTheory.Measure.dirac ()) G ℏ R η ∧
      ¬ UnsolvedTargets.imperfectDecoding 2 (actualError (orbital R)) (actualInfo (orbital R))
        (fieldLoss (MeasureTheory.Measure.dirac ()) G ℏ R) G ℏ := by
  obtain ⟨R,G,h⟩ := continuum_counterexample (MeasureTheory.Measure.dirac ()) hh he
  have herr : actualError (orbital R) ∈ Set.Icc (0:ℝ) 1 := by rw [h.error]; norm_num
  exact ⟨R,G,h,fun claim => h.violation.2.not_ge (claim le_rfl herr h.data.coupling hh).2⟩

#print axioms local_target_fails
#print axioms FromAxioms.LocalReset.continuum_counterexample
#print axioms FromAxioms.LocalReset.Family.full_vacuum
#print axioms FromAxioms.LocalReset.exterior
#print axioms FromAxioms.LocalReset.physical_counterexample
#print axioms FromAxioms.LocalReset.simultaneous
#print axioms FromAxioms.LocalReset.sourced
#print axioms FromAxioms.LocalReset.kernel
#print axioms FromAxioms.LocalReset.regulated
#print axioms FromAxioms.LocalReset.affine_vacuum
#print axioms FromAxioms.LocalReset.dilation
#print axioms FromAxioms.LocalReset.counterexample

end LocalResetCheck
