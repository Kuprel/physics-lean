import FromAxioms.Causality
import FromAxioms.PhotonCalibration

/-!
# Frame changes of the effective photon equation

Use the project's causal-order version of frame symmetry and causal locality with its explicit
clock reciprocity condition. The momentum and potential are represented
as four-vectors after raising indices. Their invariant virtuality, and
hence the scalar relative error bound, survive changes of frame. A bound
on the Euclidean length of a momentum is imposed in one reference frame.
-/
namespace FromAxioms.PhotonFrames
noncomputable section
open Matrix Forces MassiveResponse PhotonAction PhotonElimination PhotonBounds
  Causality Wigner

abbrev Events := EuclideanSpace ℝ (Fin 3) × ℝ

def transport (L : Wigner.timeKeeping) (k : Vec) := toMatrix L *ᵥ k

theorem virtuality (L : Wigner.timeKeeping) (k : Vec) :
    ksq (transport L k) = ksq k := by
  simpa only [transport, Wigner.interval, sq, ← ksq_eq] using (isFrame_toMatrix L).interval_mulVec k

theorem preserves (L : Wigner.timeKeeping) (k A : Vec) :
    kdot (transport L k) (transport L A) = kdot k A := by
  have polar (p q : Vec) : ksq (p + q) = ksq p + ksq q + 2 * kdot p q := by
    simp only [ksq, kdot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h := virtuality L (k + A)
  rw [show transport L (k + A) = transport L k + transport L A from mulVec_add ..,
    polar, polar, virtuality, virtuality] at h
  linarith

theorem covariance (L : Wigner.timeKeeping) (M g : ℝ) (k A : Vec) :
    effective M g (transport L k) (transport L A) = transport L (effective M g k A) := by
  rw [effective, effective, form, form, virtuality, preserves]
  simp only [transport, mulVec_smul, mulVec_add]

theorem relative {M E : ℝ} {k : Vec} (h : Band M E k) (g : ℝ) (A : Vec)
    (L : Wigner.timeKeeping) :
    ‖effective M g (transport L k) (transport L A) -
      leading (transport L k) (transport L A)‖ ≤
      g^2 * E^2 / (M^2 - E^2) * ‖leading (transport L k) (transport L A)‖ := by
  have hd := sub_pos.mpr h.gap
  have hp := denominator h.pole
  rw [effective, virtuality, sub_smul, one_smul, sub_right_comm, sub_self, zero_sub,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg g),
    abs_of_pos hp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h.virtuality (sq_nonneg _))
    hd (by linarith [(abs_le.mp h.virtuality).1])

/-- An allowed frame acts by a translation and one Lorentz matrix. That
same matrix transports the solved current and keeps its fractional
error estimate. -/
theorem from_relativity {c M E : ℝ} {G : Subgroup (Equiv.Perm Events)}
    (hs : Causality.Relativity c G) {f : Equiv.Perm Events} (hf : f ∈ G)
    {k : Vec} (h : Band M E k) (g : ℝ) (A : Vec) :
    ∃ L : Wigner.timeKeeping,
      (∀ p, toCoords (stretch c (f p)) = toCoords (stretch c (f 0)) +
        transport L (toCoords (stretch c p))) ∧
      effective M g (transport L k) (transport L A) = transport L (effective M g k A) ∧
      ‖transport L (effective M g k A) - leading (transport L k) (transport L A)‖ ≤
        g^2 * E^2 / (M^2 - E^2) * ‖leading (transport L k) (transport L A)‖ := by
  obtain ⟨L, hL⟩ := poincare_3d hs hf
  refine ⟨L, hL, covariance .., ?_⟩
  rw [← covariance]
  exact relative h g A L

end
end FromAxioms.PhotonFrames
