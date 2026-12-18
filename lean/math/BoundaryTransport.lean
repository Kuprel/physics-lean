import math.AdSReadings

/-! # Stress reconstruction and classical variation on the transmitted profiles -/
namespace Theory.BoundaryTransport
noncomputable section
open AdSBoundary AdSGravity RecordSignals AdSSymmetry
open BTZ (radius reciprocal)
open Holography (brownHenneaux)

variable {I X : Type*} {R : Experiment I X ℝ} {L : ℝ}

/-- Read the two stress combinations at the two attainable endpoints.
The spatial coordinate in the Bondi chart uses the clock unit. -/
def Signals (R : Experiment I X ℝ) (F : Profile × Profile) (i : I) (z : X)
    (r u : ℝ) (s : AdSReadings.Coeff) : Prop :=
  let c := R.limit
  let x := (R.chart i z).1
  let t := (R.chart i z).2
  ∃ l m, R.can i z l ∧ R.can i z m ∧
    R.chart i l = (x-c*u,t+u) ∧ R.chart i m = (x+c*u,t+u) ∧
    value (s.1 + s.2) ![t+u,r,(R.chart i l).1/c] = F.1.val (t+x/c) ∧
    value (s.1 - s.2) ![t+u,r,(R.chart i m).1/c] = F.2.val (t-x/c)
end
end Theory.BoundaryTransport
