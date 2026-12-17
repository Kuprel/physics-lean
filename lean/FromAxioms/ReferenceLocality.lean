import FromAxioms.FaithfulActions
import FromAxioms.ModularExtension
import FromAxioms.PatchCovariance

/-!
# Modular locality on the reference product

The vacuum is standard for both algebras. The state being tested
can have nontrivial kernel on either side. The support extensions
implement the graph powers on the state and factor the vacuum boost.
-/
namespace FromAxioms.NullPatch
noncomputable section
open WedgeCorrelation WeylVacuum CutEntropy RelativeGraph MeasureTheory
open scoped InnerProductSpace ClosedSubmodule
variable {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S D : Spectrum} (V : Vacuum S H) (R : Vacuum D G) (P : Product H G E)

/-- No faithfulness or finiteness assumption on the input vector. -/
def local_actions (t : ℝ) (x : E) :
    LocalActions (motion V R P) (left V R P) (P.pair V.Ω R.Ω) x t :=
  Resolvent.all_actions (standard V R P t) x (vacuum_powers V R P t)

theorem at_origin : AtOrigin V R P :=
  fun x _ => ⟨local_actions V R P 0 x⟩

theorem local_powers : LocalPowers (motion V R P) (left V R P) (P.pair V.Ω R.Ω) :=
  all_cuts V R P P (at_origin V R P)

theorem graph_midpoint (x : States E) {h : ℝ} (hh : 0 ≤ h)
    (i : Integrable ((graphs V R P).deficit x (-h)) spectralMeasure) :
    2*(graphs V R P).entropy spectralMeasure x 0 ≤
      (graphs V R P).entropy spectralMeasure x (-h) + (graphs V R P).entropy spectralMeasure x h := by
  exact midpoint_of_local V R P x hh i (local_powers V R P)

end
end FromAxioms.NullPatch
