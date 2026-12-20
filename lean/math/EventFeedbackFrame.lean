import math.EinsteinCalibration
import math.FlatEvolution

/-!
# Why the Einstein combination in this four-dimensional model?

Use the existing classification of symmetric local metric laws
that are smooth in the second jet, covariant under the specified
frame changes and conserved. Calibrate zero at flat data and the
response to one standard jet. Evaluate on isotropic curvature.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

open Lovelock

def diagonal (u v : ℝ) : Matrix4 := fun i j => if i = j then if i = 0 then u else v else 0

/-- A representative second jet with two sectional curvature parameters.
H is the expansion rate and K its proper time derivative. -/
def jet (H K : ℝ) : Jet :=
  ⟨fun i j k l =>
    if i = j ∧ k = l then
      if i = 0 then 0 else if k = 0 then 2*(K+H^2) else -(H^2)
    else 0,by
      constructor
      · intro i j k l
        by_cases e : i = j
        · subst j; rfl
        simp [e,Ne.symm e]
      intro i j k l
      by_cases e : k = l
      · subst l; rfl
      simp [e,Ne.symm e]⟩

theorem timelike (H K : ℝ) (i : Idx) (p : i ≠ 0) :
    riemann (jet H K) i 0 i 0 = -(K+H^2) := by
  simp [riemann_formula,jet,p,Ne.symm p]
  ring

theorem spacelike (H K : ℝ) (i j : Idx) (p : i ≠ 0) (q : j ≠ 0) (s : i ≠ j) :
    riemann (jet H K) i j i j = H^2 := by
  simp [riemann_formula,jet,p,q,s,Ne.symm s]

set_option maxHeartbeats 1800000 in
theorem ricci_frame (H K : ℝ) :
    ricci (jet H K) = diagonal (-3*(K+H^2)) (K+3*H^2) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [ricci,riemann_formula,jet,diagonal,Lovelock.sign,Fin.sum_univ_four] <;> ring

theorem scalar_frame (H K : ℝ) : scalar (jet H K) = 6*(K+2*H^2) := by
  simp [scalar,ricci_frame,diagonal,Lovelock.sign,Fin.sum_univ_four]
  ring

theorem response (H K : ℝ) :
    einstein (jet H K) = diagonal (3*H^2) (-2*K-3*H^2) := by
  funext i j
  rw [einstein,ricci_frame,scalar_frame]
  by_cases p : i = j
  · subst j
    simp [diagonal,eta,Lovelock.sign]
    split <;> ring
  simp [diagonal,eta,p]

structure Calibrated (T : Natural) (κ : ℝ) : Prop where
  flat : T.offset = 0
  scale : κ*T.slope = 1

theorem exists_calibrated {κ : ℝ} (p : 0 < κ) : ∃ T, Calibrated T κ := by
  refine ⟨canonical 0 κ⁻¹,?_,?_⟩
  · exact Natural.flat_value _ _
  rw [Natural.response_value,mul_inv_cancel₀ p.ne']

variable {T : Natural} {κ : ℝ}

theorem Calibrated.law (v : Calibrated T κ) (H K ρ p : ℝ) :
    T.components (jet H K) = diagonal ρ p ↔
      3*H^2 = κ*ρ ∧ 2*K+3*H^2 = -(κ*p) := by
  have r : T.Represents 0 κ := (T.represents_iff 0 κ).mpr
    ⟨v.scale,by rw [v.flat,mul_zero]⟩
  rw [r _ _]
  simp only [response,zero_mul,add_zero]
  constructor
  · intro h
    have a := h 0 0
    have b := h 1 1
    simp [diagonal] at a b
    exact ⟨a,by linarith only [b]⟩
  rintro ⟨a,b⟩ i j
  by_cases e : i = j
  · subst j
    simp [diagonal]
    split
    · exact a
    linarith only [b]
  simp [diagonal,e]

theorem Calibrated.metric (v : Calibrated T κ) {a : ℝ} (u : 0 < a) (H K ρ p : ℝ) :
    T.components (jet H K) = diagonal ρ p ↔
    FlatExpansion.source a H K 0 = FlatExpansion.isotropic (κ*ρ) (a^2*(κ*p)) := by
  rw [v.law,FlatExpansion.components u,add_zero,zero_sub]

end
end Theory.EventGeometry.Feedback
