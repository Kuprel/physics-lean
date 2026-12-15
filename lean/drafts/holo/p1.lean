import Mathlib
import FromAxioms.Raychaudhuri
import FromAxioms.Curvature
import FromAxioms.Scales

namespace FromAxioms.Holography

open Set MeasureTheory Filter Topology Real
open FromAxioms.Raychaudhuri

/-! ## The covariant entropy bound -/

/-- helper -/
theorem entropy_flux_le (θ θ' s s' ρ : ℝ → ℝ) (l2 L : ℝ) (hl : 0 < l2)
    (hθc : ContinuousOn θ (Icc 0 L)) (hθd : ∀ x ∈ Ioo 0 L, HasDerivAt θ (θ' x) x)
    (hsc : ContinuousOn s (Icc 0 L)) (hsd : ∀ x ∈ Ioo 0 L, HasDerivAt s (s' x) x)
    (hfocus : ∀ x ∈ Ioo 0 L, θ' x ≤ -(θ x) ^ 2 / 2 - ρ x)
    (hgrad : ∀ x ∈ Ioo 0 L, s' x ≤ ρ x / (4 * l2))
    (h0 : s 0 ≤ -θ 0 / (4 * l2)) :
    ∀ x ∈ Icc 0 L, s x ≤ -θ x / (4 * l2) := by
  intro x hx
  have hanti : AntitoneOn (fun y => s y + θ y / (4 * l2)) (Icc 0 L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) (hsc.add (hθc.div_const _)) ?_ ?_
    · intro y hy
      rw [interior_Icc] at hy
      have hd : HasDerivAt (fun y => s y + θ y / (4 * l2)) (s' y + θ' y / (4 * l2)) y :=
        (hsd y hy).fun_add ((hθd y hy).div_const _)
      exact hd.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hd : HasDerivAt (fun y => s y + θ y / (4 * l2)) (s' y + θ' y / (4 * l2)) y :=
        (hsd y hy).fun_add ((hθd y hy).div_const _)
      rw [hd.deriv]
      have h1 := hfocus y hy
      have h2 := hgrad y hy
      have h3 : θ' y / (4 * l2) ≤ (-(θ y) ^ 2 / 2 - ρ y) / (4 * l2) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have h4 : (-(θ y) ^ 2 / 2 - ρ y) / (4 * l2)
          = -((θ y) ^ 2 / (8 * l2)) - ρ y / (4 * l2) := by
        field_simp
        ring
      have h5 : 0 ≤ (θ y) ^ 2 / (8 * l2) := by positivity
      linarith
  have hx0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_refl 0, hx.1.trans hx.2⟩
  have h6 : s x + θ x / (4 * l2) ≤ s 0 + θ 0 / (4 * l2) := hanti hx0 hx hx.1
  have h7 : -θ 0 / (4 * l2) = -(θ 0 / (4 * l2)) := neg_div _ _
  have h8 : -θ x / (4 * l2) = -(θ x / (4 * l2)) := neg_div _ _
  linarith

theorem covariant_entropy_bound (θ θ' s s' ρ area : ℝ → ℝ) (l2 L : ℝ) (hl : 0 < l2)
    (hL : 0 ≤ L)
    (hθc : ContinuousOn θ (Icc 0 L)) (hθd : ∀ x ∈ Ioo 0 L, HasDerivAt θ (θ' x) x)
    (hsc : ContinuousOn s (Icc 0 L)) (hsd : ∀ x ∈ Ioo 0 L, HasDerivAt s (s' x) x)
    (hAc : ContinuousOn area (Icc 0 L))
    (hAd : ∀ x ∈ Ioo 0 L, HasDerivAt area (θ x * area x) x)
    (hApos : ∀ x ∈ Icc 0 L, 0 ≤ area x)
    (hfocus : ∀ x ∈ Ioo 0 L, θ' x ≤ -(θ x) ^ 2 / 2 - ρ x)
    (hgrad : ∀ x ∈ Ioo 0 L, s' x ≤ ρ x / (4 * l2))
    (h0 : s 0 ≤ -θ 0 / (4 * l2)) :
    ∫ x in 0..L, s x * area x ≤ (area 0 - area L) / (4 * l2) := by
  have hflux := entropy_flux_le θ θ' s s' ρ l2 L hl hθc hθd hsc hsd hfocus hgrad h0
  have hint1 : IntervalIntegrable (fun x => s x * area x) volume 0 L :=
    (hsc.mul hAc).intervalIntegrable_of_Icc hL
  have hint2 : IntervalIntegrable (fun x => θ x * area x) volume 0 L :=
    (hθc.mul hAc).intervalIntegrable_of_Icc hL
  have hFTC : ∫ x in 0..L, θ x * area x = area L - area 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hAc hAd hint2
  have hmono : ∫ x in 0..L, s x * area x
      ≤ ∫ x in 0..L, -(1 / (4 * l2)) * (θ x * area x) := by
    refine intervalIntegral.integral_mono_on hL hint1 (hint2.const_mul _) ?_
    intro x hx
    calc s x * area x ≤ -θ x / (4 * l2) * area x :=
          mul_le_mul_of_nonneg_right (hflux x hx) (hApos x hx)
      _ = -(1 / (4 * l2)) * (θ x * area x) := by ring
  rw [intervalIntegral.integral_const_mul, hFTC] at hmono
  calc ∫ x in 0..L, s x * area x ≤ -(1 / (4 * l2)) * (area L - area 0) := hmono
    _ = (area 0 - area L) / (4 * l2) := by ring

end FromAxioms.Holography
