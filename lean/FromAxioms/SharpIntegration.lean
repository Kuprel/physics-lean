import FromAxioms.SharpBump
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integration by parts in a shrinking time interval

A derivative of a normalized bump need not satisfy uniform bounds.
Subtract the derivative of the product first, then use the unit-mass
estimate on the new integrand.
-/
namespace FromAxioms.SharpIntegration
open Filter Topology MeasureTheory Set
open SliceApprox (ρ bump)
noncomputable section
variable {r : ℝ} {s : ℝ} {K L J : ℝ → ℂ}

theorem support (s : ℝ) (hr : 0 < r) (f : ℝ → ℂ) :
    HasCompactSupport (fun u => ρ s hr u • f u) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := s) (b := s+r))
  intro u hu
  rw [(SharpBump.outside s hr hu).eq_of_nhds,zero_smul]

theorem estimate (hr : 0 < r) (j : Integrable J)
    (h : ∀ u, u ∉ Icc s (s+r) → J u = 0)
    (c : ∀ u ∈ Icc s (s+r), ContinuousAt K u)
    (d : ∀ u ∈ Icc s (s+r),
      HasDerivAt (fun x => ρ s hr x • L x) (J u - ρ s hr u • K u) u)
    {z : ℂ} {ε : ℝ} (b : ∀ u ∈ Icc s (s+r), ‖K u - z‖ ≤ ε) :
    ‖(∫ u, J u) - z‖ ≤ ε := by
  have off (u : ℝ) (hu : u ∉ Icc s (s+r)) (f : ℝ → ℂ) :
      (fun x => ρ s hr x • f x) =ᶠ[𝓝 u] (fun _ => 0) := by
    filter_upwards [SharpBump.outside s hr hu] with x hx
    rw [hx,zero_smul]
  have hK : Continuous (fun x => ρ s hr x • K x) := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    by_cases p : u ∈ Icc s (s+r)
    · exact (SharpBump.deriv_at s hr u).continuousAt.smul (c u p)
    exact continuousAt_const.congr (off u p K).symm
  have iK := hK.integrable_of_hasCompactSupport (μ := volume) (support s hr K)
  have a (u : ℝ) :
      HasDerivAt (fun x => ρ s hr x • L x) (J u - ρ s hr u • K u) u := by
    by_cases p : u ∈ Icc s (s+r)
    · exact d u p
    rw [h u p,(SharpBump.outside s hr p).eq_of_nhds,zero_smul,sub_zero]
    exact (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq (off u p L)
  have hL : Continuous (fun x => ρ s hr x • L x) :=
    continuous_iff_continuousAt.mpr fun u => (a u).continuousAt
  have e := integral_eq_zero_of_hasDerivAt_of_integrable a (j.sub iK)
    (hL.integrable_of_hasCompactSupport (support s hr L))
  rw [integral_sub j iK] at e
  rw [sub_eq_zero.mp e]
  exact SharpSmears.average s hr iK fun u l v => b u ⟨l.le,v.le⟩

end
end FromAxioms.SharpIntegration
