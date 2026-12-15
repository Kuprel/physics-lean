import FromAxioms.Links
import FromAxioms.GravityLinks
import FromAxioms.QEDScattering

/-!
# Connecting the force laws and the temperature formula to their physical inputs
-/
namespace FromAxioms.PhysicalLinks
open Filter Topology Matrix Forces
noncomputable section

/-- The actual first and second derivatives solve the static radial
field equation away from the source. -/
theorem yukawa_equation (μ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (yukawa μ) (deriv (yukawa μ) r) r ∧
    HasDerivAt (deriv (yukawa μ))
      (μ ^ 2 * yukawa μ r - 2 / r * deriv (yukawa μ) r) r := by
  have he : deriv (yukawa μ) =ᶠ[𝓝 r]
      fun x => -(μ * x + 1) * Real.exp (-(μ * x)) / (x * x) := by
    filter_upwards [eventually_ne_nhds hr] with x hx
    exact (yukawa_deriv μ x hx).deriv
  rw [(yukawa_deriv μ r hr).deriv, ← eq_sub_iff_add_eq.mpr (yukawa_solves μ r hr)]
  exact ⟨yukawa_deriv μ r hr, (yukawa_deriv2 μ r hr).congr_of_eventuallyEq he⟩

/-- At nonzero spatial frequency the photon exchange equals minus the
second current paired with any Maxwell solution for the first charge.
The minus sign converts the source contraction to potential energy. -/
theorem static_exchange_from_maxwell (ξ q₁ q₂ : ℝ) (k A : Fin 4 → ℝ)
    (h0 : k 0 = 0) (hk : ksq k ≠ 0)
    (field : ∀ μ, ∑ ν, sgn ν * k ν * (k ν * A μ - k μ * A ν) = staticCurrent q₁ μ) :
    QEDScattering.exchange ξ k ![q₁, 0, 0, 0] ![q₂, 0, 0, 0] =
      -(∑ μ, sgn μ * staticCurrent q₂ μ * A μ) := by
  have he := Links.coulomb_weight_from_maxwell_equation q₁ q₂ k A h0 field
  have hs : ksq k = k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
    rw [ksq_eq, h0]
    ring
  rw [QEDScattering.static_exchange _ _ _ _ h0, ← hs, div_eq_iff hk,
    neg_mul, mul_comm _ (ksq k), he, neg_neg]

/-- In ingoing coordinates the stationary generator ∂ᵥ has squared norm
tending to -1 at spatial infinity. With physical time v/c the generator
is c ∂ᵥ, whose squared norm tends to -c². -/
theorem normalized_time (m c s : ℝ) :
    Tendsto (fun r : ℝ => c ^ 2 * Schwarzschild.ingoing m r r⁻¹ s 0 0)
      atTop (𝓝 (-(c ^ 2))) := by
  change Tendsto (fun r : ℝ => c ^ 2 * -(1 - 2 * m * r⁻¹)) _ _
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (hi.const_mul (2 * m))).neg.const_mul (c ^ 2))

/-- The covariant acceleration of c ∂ᵥ has v-component c² Γᵛᵥᵥ.
Its horizon value fixes the period in seconds, 2πc/κ. The temperature
is conditional on the thermal interpretation of this period. -/
theorem hawking_from_normalized_time (G hbar c kB M s co csc : ℝ)
    (hG : 0 < G) (hc : 0 < c) (hk : 0 < kB) (hM : 0 < M) :
    let m := G * M / c ^ 2
    let κ := c ^ 2 * Schwarzschild.ingoingConnection m (2*m) (2*m)⁻¹ s co csc 0 0 0
    Tendsto (fun r : ℝ => c ^ 2 * Schwarzschild.ingoing m r r⁻¹ s 0 0)
      atTop (𝓝 (-(c ^ 2))) ∧
    κ = c ^ 4 / (4 * G * M) ∧
    Unruh.kmsTemperature hbar kB (2 * Real.pi * c / κ) =
      Scales.temperature G hbar c kB M := by
  intro m κ
  have hm : 0 < m := by unfold m; positivity
  have hf : Schwarzschild.lapse m (2*m)⁻¹ = 0 := by
    rw [Schwarzschild.lapse, mul_inv_cancel₀ (by positivity : 2*m ≠ 0), sub_self]
  have he : κ = Unruh.surfaceGravity c (2 * G * M / c ^ 2) := by
    unfold κ
    rw [Schwarzschild.horizon_generator _ _ _ _ _ _ hf 0, if_pos rfl,
      Schwarzschild.surface_gravity hm.ne',
      show 2 * G * M / c ^ 2 = 2 * m by unfold m; ring,
      Unruh.surfaceGravity_eq _ _ (by positivity), Unruh.surfaceGravity_eq _ _ (by positivity)]
    ring
  rw [he]
  exact ⟨normalized_time m c s, Unruh.surfaceGravity_schwarzschild G c M hG hc hM,
    Unruh.hawking_temperature G hbar c kB M hG hc hk hM⟩

end
end FromAxioms.PhysicalLinks
