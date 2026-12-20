import math.CylinderStress
import math.EventFeedbackTolerance

/-!
# Predicting a bulk return from three boundary readings

The hypotheses give the local response law for packet stress and specify
the phase ranges. All numerical inputs are returns on the boundary.
There are no time stamps or values of the coupling in the data.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open Real EventGeometry.Feedback

structure Window (C : History) (s t : ℝ) : Prop where
  early : s ∈ C.D
  light_pos : 0 < C.η s
  light_le : C.η s ≤ π
  rest_le : C.τ s ≤ 4*π/3
  late : t ∈ C.D
  next_nonneg : 0 ≤ C.η t
  next_le : C.η t ≤ π

variable {C : History} {s t κ : ℝ} {T : Lovelock.Natural}

theorem same_law :
    bulkModel.Responds T C ↔ boundaryModel.Responds T C :=
  bulkModel.responds_iff.trans boundaryModel.responds_iff.symm

theorem forecast (k : 0 < κ) (v : Calibrated T κ) (law : bulkModel.Responds T C)
    (w : Window C s t)
    (L : boundaryModel.light (C.η s) = 499/625)
    (M : boundaryModel.rest (C.τ s) = 577/625)
    (N : boundaryModel.light (C.η t) = 247/625) :
    bulkModel.rest (C.τ t) = 601/625 ∧ boundaryModel.rest (C.τ t) = 601/625 ∧
    κ = 75/π^2 ∧ C.a t = 19/3 ∧ Lovelock.scalar (jet (C.H t) (C.K t)) = 1458/(6859*π^2) := by
  obtain ⟨f,g,r⟩ := bulkModel.responds_iff.mp law
  rw [(boundaryModel.read r w.early).2] at L
  rw [(boundaryModel.read r w.early).1] at M
  rw [(boundaryModel.read r w.late).2] at N
  have b := probe_predicts k v r w.early w.light_pos w.light_le w.rest_le w.late w.next_nonneg
    w.next_le L M N
  rw [(bulkModel.read r w.late).1,(boundaryModel.read r w.late).1]
  exact ⟨b.1,b⟩

theorem attained : ∃ T : Lovelock.Natural, Calibrated T (75/π^2) ∧
    ∃ C s t, bulkModel.Responds T C ∧ Window C s t ∧
      boundaryModel.light (C.η s) = 499/625 ∧ boundaryModel.rest (C.τ s) = 577/625 ∧
      boundaryModel.light (C.η t) = 247/625 ∧ bulkModel.rest (C.τ t) = 601/625 := by
  obtain ⟨T,v,C,f,g,r,s,us,t,ut,a,b,c,d,e,L,M,N⟩ := probe_attained
  refine ⟨T,v,C,s,t,bulkModel.responds_iff.mpr ⟨f,g,r⟩,⟨us,a,b,c,ut,d,e⟩,?_,?_,?_,?_⟩
  · exact (boundaryModel.read r us).2.trans L
  · exact (boundaryModel.read r us).1.trans M
  · exact (boundaryModel.read r ut).2.trans N
  exact (bulkModel.read r ut).1.trans (probe_predicts
    EventGeometry.Feedback.strength_pos v r us a b c ut d e L M N).1

/-- The same data fed to a clock running at fixed scale one. -/
def staticReading (N : ℝ) := bulkModel.rest (probe.lightTime N)

theorem tolerance (k : 0 < κ) (v : Calibrated T κ) (law : bulkModel.Responds T C)
    (w : Window C s t)
    (L : |boundaryModel.light (C.η s) - 499/625| ≤ 1/1000)
    (M : |boundaryModel.rest (C.τ s) - 577/625| ≤ 1/1000)
    (N : |boundaryModel.light (C.η t) - 247/625| ≤ 1/1000) :
    |bulkModel.rest (C.τ t) - 601/625| ≤ 7/625 ∧
    |boundaryModel.rest (C.τ t) - 601/625| ≤ 7/625 ∧
    71/π^2 ≤ κ ∧ κ ≤ 79/π^2 ∧ 61/10 ≤ C.a t ∧ C.a t ≤ 33/5 ∧
    staticReading (boundaryModel.light (C.η t)) ≤ 578/625 := by
  obtain ⟨f,g,r⟩ := bulkModel.responds_iff.mp law
  rw [(boundaryModel.read r w.early).2] at L
  rw [(boundaryModel.read r w.early).1] at M
  rw [(boundaryModel.read r w.late).2] at N
  have b := probe_tolerates k v r w.early w.light_pos w.light_le w.rest_le w.late w.next_nonneg
    w.next_le L M N
  rw [(bulkModel.read r w.late).1,(boundaryModel.read r w.late).1,staticReading,
    (boundaryModel.read r w.late).2,Model.rest_eq]
  exact ⟨b.1,b⟩

theorem separation (k : 0 < κ) (v : Calibrated T κ) (law : bulkModel.Responds T C)
    (w : Window C s t)
    (L : |boundaryModel.light (C.η s) - 499/625| ≤ 1/1000)
    (M : |boundaryModel.rest (C.τ s) - 577/625| ≤ 1/1000)
    (N : |boundaryModel.light (C.η t) - 247/625| ≤ 1/1000) :
    16/625 ≤ bulkModel.rest (C.τ t) - staticReading (boundaryModel.light (C.η t)) := by
  have b := tolerance k v law w L M N
  linarith only [(abs_le.mp b.1).1,b.2.2.2.2.2.2]

end
end Theory.Cylinder

