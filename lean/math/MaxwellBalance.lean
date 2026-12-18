import math.MaxwellComponents

/-!
# Integral laws for the actual retarded field

The six faces of any closed rectangular box carry the electric,
magnetic, charge and energy fluxes. Their values follow from the
spacetime current alone. Smoothness is global and the source has
compact support. No support condition on the radiation is imposed.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded Poynting MaxwellPotential MeasureTheory Set
open scoped ContDiff

variable {E B j : Field} {ρ : Scalar}

theorem volume_div (hs : ∀ i, ContDiff ℝ ∞ (E i)) (V : Region) (t : ℝ) :
    ∫ y in V.V, div E (t,y) = V.outward (atTime E t) := by
  rw [← V.gauss]
  · simp only [space_deriv hs,div_at]
  · exact fun i => (hs i).comp (f := fun y => (t,y)) (contDiff_const.prodMk contDiff_id)

theorem surface_electric (h : MaxwellLaws E B j ρ) (V : Region) (t : ℝ) :
    V.outward (atTime E t) = ∫ y in V.V, ρ (t,y) := by
  rw [← volume_div h.e,h.electric_flux]

theorem surface_magnetic (h : MaxwellLaws E B j ρ) (V : Region) (t : ℝ) :
    V.outward (atTime B t) = 0 := by
  rw [← volume_div h.b,h.magnetic_flux]
  simp

theorem transport (hs : ∀ i, ContDiff ℝ ∞ (j i)) (he : ContDiff ℝ ∞ ρ)
    (hc : dir T ρ + div j = 0) (V : Region) (t : ℝ) :
    HasDerivAt (fun s => ∫ y in V.V, ρ (s,y)) (-V.outward (atTime j t)) t := by
  have h := Poynting.rate he V t
  rw [eq_neg_of_add_eq_zero_left hc] at h
  rw [← volume_div hs]
  simpa only [Pi.neg_apply,integral_neg] using h

variable {J : Covector}

theorem charge_rate (hj : ContDiff ℝ ∞ J) (h : divergence J = 0) (V : Region) (t : ℝ) :
    HasDerivAt (fun s => ∫ y in V.V, charge J (s,y)) (-V.outward (atTime (current J) t)) t :=
  transport (fun i => (smooth_component hj (axis i)).neg) (smooth_component hj T)
    ((split_divergence J).symm.trans h) V t

/-- Simultaneous flux and energy measurements for every source in
the solvability class, with explicit face integrals. -/
theorem causal_box (hj : ContDiff ℝ ∞ J) (hc : HasCompactSupport J) (h : divergence J = 0)
    (l u : Space) (hle : l ≤ u) (t : ℝ) :
    let E := electric (causalStrength J)
    let B := magnetic (causalStrength J)
    faces l u (atTime E t) = (∫ y in Icc l u, charge J (t,y)) ∧
    faces l u (atTime B t) = 0 ∧
    HasDerivAt (fun s => ∫ y in Icc l u, charge J (s,y)) (-faces l u (atTime (current J) t)) t ∧
    HasDerivAt (fun s => ∫ y in Icc l u, energy 1 1 E B (s,y))
      (-(∫ y in Icc l u, work (current J) E (t,y)) - faces l u (atTime (flow 1 E B) t)) t := by
  have all := from_current hj hc h
  let R := box l u hle
  exact ⟨surface_electric all R t, surface_magnetic all R t, charge_rate hj h R t,
    poynting all.toEquations R t⟩

/-- Vanishing power loss at all times gives exactly conserved
electromagnetic energy in the region. -/
theorem energy_constant (h : MaxwellLaws E B j ρ) (V : Region)
    (hw : ∀ t, (∫ y in V.V, work j E (t,y)) = 0)
    (hf : ∀ t, V.outward (atTime (flow 1 E B) t) = 0) (s t : ℝ) :
    (∫ y in V.V, energy 1 1 E B (s,y)) = ∫ y in V.V, energy 1 1 E B (t,y) := by
  have d (r) := poynting h.toEquations V r
  simp only [hw,hf,neg_zero,sub_zero] at d
  exact is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt) (fun r => (d r).deriv) s t

end
end Theory.Electrodynamics
