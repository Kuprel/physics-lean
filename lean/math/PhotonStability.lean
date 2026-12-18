import math.PhotonEnergy
import math.SpectralBounds

/-!
# What the energy bound determines in the two-vector model

The same longitudinal quadratic form occurs with opposite signs for
temporal velocities and for spatial gradients. A common lower bound
therefore kills it. Transverse velocities give a closed bound on the
mixing, even if the kinetic form has a null direction. A nonzero
restoring mass for the lighter vector is still possible.
-/
namespace Theory.PhotonStability
noncomputable section
open PhotonEnergy PremiseLinks

theorem bounded_quadratic {a c L : ℝ} (h : ∀ t : ℝ, L ≤ a * t^2 + c) : 0 ≤ a := by
  by_contra! hn
  have hc : L ≤ c := by simpa using h 0
  have ht := h (Real.sqrt ((L - c - 1) / a))
  rw [Real.sq_sqrt (div_nonneg_of_nonpos (by linarith) hn.le), mul_div_cancel₀ _ hn.ne] at ht
  linarith
end
end Theory.PhotonStability

namespace Theory.PhotonStability
noncomputable section
open PhotonEnergy PremiseLinks

variable {M g b d u v L : ℝ}

theorem cancellation (floor : EnergyFloor (Set.range (energy M g b d u v)) L) (x y : ℝ) :
    longitudinalForm g b d v x y = 0 := by
  have ht : 0 ≤ -longitudinalForm g b d v x y / 2 := by
    apply bounded_quadratic (L := L) (c := 0)
    intro t
    apply (floor _ ⟨.temporal (t*x) (t*y), rfl⟩).trans_eq
    rw [temporal]
    unfold longitudinalForm
    ring
  have hs : 0 ≤ longitudinalForm g b d v x y / 2 := by
    apply bounded_quadratic (L := L) (c := (u*x^2 + M^2*y^2) / 2)
    intro t
    apply (floor _ ⟨.longitudinal t x y, rfl⟩).trans_eq
    rw [longitudinal]
    ring
  linarith

theorem restrictions (floor : EnergyFloor (Set.range (energy M g b d u v)) L) :
    b = -1 ∧ d = -g ∧ v = 0 ∧ 0 ≤ u ∧ g^2 ≤ 1 := by
  have hb := cancellation floor 1 0
  have hv := cancellation floor 0 1
  have hd := cancellation floor 1 1
  norm_num [longitudinalForm] at hb hv hd
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · have hu : 0 ≤ u / 2 := by
      apply bounded_quadratic (L := L) (c := 0)
      intro t
      apply (floor _ ⟨.longitudinal 0 t 0, rfl⟩).trans_eq
      rw [longitudinal]
      ring
    linarith
  · have hg : 0 ≤ (1 - g^2) / 2 := by
      apply bounded_quadratic (L := L) (c := 0)
      intro t
      apply (floor _ ⟨.transverse t (-g*t), rfl⟩).trans_eq
      rw [transverse_energy]
      ring
    linarith

/-- The bound is sharp. Equality in the mixing bound is allowed by the energy bound. -/
theorem suffices_for_floor (M : ℝ) (hu : 0 ≤ u) (hg : g^2 ≤ 1) :
    EnergyFloor (Set.range (energy M g (-1) (-g) u 0)) 0 := by
  rintro _ ⟨trial, rfl⟩
  cases trial with
  | temporal x y => simp [temporal, longitudinalForm]
  | transverse x y =>
      rw [transverse_energy]
      have h := mul_nonneg (sub_nonneg.mpr hg) (sq_nonneg y)
      nlinarith only [h, sq_nonneg (x + g*y)]
  | longitudinal r x y =>
      simp [longitudinal, longitudinalForm]
      positivity

theorem iff_floor :
    (∃ L, EnergyFloor (Set.range (energy M g b d u v)) L) ↔
      b = -1 ∧ d = -g ∧ v = 0 ∧ 0 ≤ u ∧ g^2 ≤ 1 := by
  constructor
  · rintro ⟨L, h⟩
    exact restrictions h
  · rintro ⟨rfl, rfl, rfl, hu, hg⟩
    exact ⟨0, suffices_for_floor M hu hg⟩

/-- Having a floor alone cannot force a zero mass term. This is a
statement about these trials, not about the full set of 26 sources. -/
theorem mass_not_fixed (M g : ℝ) (hg : g^2 ≤ 1) :
    (∀ u : ℝ, EnergyFloor (Set.range (energy M g (-1) (-g) u 0)) 0 ↔ 0 ≤ u) := by
  intro u
  exact ⟨fun h => (restrictions h).2.2.2.1, fun hu => suffices_for_floor M hu hg⟩
end
end Theory.PhotonStability
