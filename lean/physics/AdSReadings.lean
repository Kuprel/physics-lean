import math.AdSReadings
import physics.Axioms
import physics.RecordSignals
import physics.ExperimentalConditions

namespace Theory.AdSReadings
noncomputable section
open Curvature AntiDeSitter
variable {d : ℕ} {L : ℝ}

open AdSBoundary

open Axioms ExperimentalConditions RecordSignals
variable {I X : Type*} {R : Experiment I X ℝ}

/-- Two boundary data sent from the same event reach the endpoints
of the attainable signal interval. The vacuum equation and the
propagated values both follow from the input profiles. -/
theorem boundary (records : EventLocality R)
    (bound : A24 R.elapsed R.distance) (trials : TripReplay R)
    (hL : 0 < L) (F : Profile × Profile) (i : I) (z : X) (r u : ℝ) (hu : 0 < u) :
    let c := R.limit
    let x := (R.chart i z).1
    let t := (R.chart i z).2
    ∃! s : Coeff, Solution L s.1 s.2 ∧ readout s = F ∧
      ∃ l m, R.can i z l ∧ R.can i z m ∧
        R.chart i l = (x-c*u,t+u) ∧ R.chart i m = (x+c*u,t+u) ∧
        value (s.1 + s.2) ![t+u,r,(R.chart i l).1/c] = F.1.val (t+x/c) ∧
        value (s.1 - s.2) ![t+u,r,(R.chart i m).1/c] = F.2.val (t-x/c) := by
  obtain ⟨hc,top⟩ := attained bound trials
  let x := (R.chart i z).1
  let t := (R.chart i z).2
  have reach (v : ℝ) (hv : ‖v‖ = R.limit) :
      ∃ l, R.can i z l ∧ R.chart i l = (x+u*v,t+u) := by
    have h : SignalAccess.Flash R.limit (R.chart i z) (x+u*v,t+u) := by
      refine ⟨u,hu,v,hv,?_⟩
      ext <;> simp [x,t]
    obtain ⟨a,l,ha,hl,can⟩ := realize trials top.1 i h
    exact ⟨l,records.relay i z a l (records.handoff _ _ _ ha.symm) can,hl⟩
  obtain ⟨l,left,hl⟩ := reach (-R.limit) (by rw [norm_neg,Real.norm_eq_abs,abs_of_pos hc])
  obtain ⟨m,right,hm⟩ := reach R.limit (by rw [Real.norm_eq_abs,abs_of_pos hc])
  rw [mul_neg,mul_comm u,← sub_eq_add_neg] at hl
  rw [mul_comm u] at hm
  refine ⟨reconstruct F, ⟨(bondi_vacuum hL F).2.2, readout_reconstruct F,
    l,m,left,right,hl,hm,?_⟩,?_⟩
  · rw [hl,hm]
    exact propagate hL F hc t x r u
  · rintro s ⟨hs,hs',_⟩
    exact (unique_metric hL F).unique ⟨hs,hs'⟩
      ⟨(bondi_vacuum hL F).2.2,readout_reconstruct F⟩
end
end Theory.AdSReadings
