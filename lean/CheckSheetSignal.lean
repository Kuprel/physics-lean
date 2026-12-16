import FromAxioms.SheetSignal
import FromAxioms.SignalBudget
import UnsolvedTargets

/-!
# Scope of the noisy light-sheet claim

This checks the numerical target on the channel and optical solution
constructed in SheetSignal. It permits finite-energy incoming packets
with tails outside the interval. Only the readout is confined to the
slab. Requiring the encoder to act on the slab alone is stronger.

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
