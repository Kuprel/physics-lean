import math.ThermalLimit
import math.UnsolvedTargets

/-!
# A pressure criterion for the BFSS energy limit

The hypotheses concern the unweighted singlet trace and its two pressure
limits. In particular there is no prior assumption on convergence of an
energy trace or on the error after differentiation. Proving the pressure
hypotheses for the BMN spectrum remains the model-specific problem.
-/

namespace UnsolvedTargets.BFSS
noncomputable section
open Theory LaplacePressure PressureSlope Set Filter Topology Real

/-- Finite partition traces at all positive inverse temperatures suffice
for existence of the energy in the registered definition. -/
theorem energy_of_trace {p : ℝ → ℝ} {f : ℕ → ℝ}
    (h : Data (fun _ => 1) f p) {T : ℝ} (hT : 0 < T) :
    thermalEnergy f T (mean (fun _ => 1) f T⁻¹) := by
  have ht := inv_pos.mpr hT
  refine ⟨exp (p T⁻¹),mean (fun _ => 1) f T⁻¹ * exp (p T⁻¹),?_,exp_pos _,?_,?_⟩
  · convert h.sum _ ht using 1
    funext i
    simp [term,div_eq_mul_inv,mul_comm]
  · simpa [term,div_eq_mul_inv,mul_comm] using h.moment ht
  · exact (mul_div_cancel_right₀ _ (exp_pos _).ne').symm

/-- A residual entropy `S` is allowed. The first correction to the
normalized log partition function has coefficient `5/14` times the
geometric factor, producing `9/14` in the internal energy. -/
theorem of_pressure {levels : ℕ → ℝ → ℕ → ℝ} {P : ℕ → ℝ → ℝ → ℝ}
    {Q : ℝ → ℝ → ℝ} {p : ℝ → ℝ} {S : ℝ}
    (trace : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      Data (fun _ => 1) (levels n μ) (P n μ))
    (large : ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      (∀ x, 0 < x → Tendsto (fun n => P n μ x / (n:ℝ)^2) atTop (𝓝 (Q μ x))) ∧
      (∀ x, 0 < x → DifferentiableAt ℝ (Q μ) x))
    (massless : ∀ x, 0 < x → Tendsto (fun μ => Q μ x) (𝓝[>] (0 : ℝ)) (𝓝 (p x)))
    (smooth : ∀ x, 0 < x → DifferentiableAt ℝ p x)
    (cold : Tendsto (fun x : ℝ => (p x - S) / x ^ (-(9/5 : ℝ))) atTop
      (𝓝 ((5 / 14) * ((4 : ℝ)^13 * 15^2 * (Real.pi / 7)^14) ^ (1 / 5 : ℝ)))) :
    bfssThermalEnergy levels := by
  let e (μ : ℝ) (n : ℕ) (x : ℝ) := mean (fun _ => 1) (levels n μ) x / (n:ℝ)^2
  let q (μ : ℝ) (n : ℕ) (x : ℝ) := P n μ x / (n:ℝ)^2
  have first : ∀ᶠ μ in 𝓝[>] (0 : ℝ), (∀ᶠ n in atTop, Energy (q μ n) (e μ n)) ∧
      (∀ x, 0 < x → Tendsto (fun n => q μ n x) atTop (𝓝 (Q μ x))) ∧
      (∀ x, 0 < x → DifferentiableAt ℝ (Q μ) x) := by
    filter_upwards [trace,large] with μ hm g
    refine ⟨?_,g⟩
    filter_upwards [hm,eventually_gt_atTop 0] with n hn np
    exact hn.energy.scale (by positivity)
  obtain ⟨a,b,c⟩ := successive first massless smooth cold
  refine ⟨fun T => measured p T⁻¹ / T ^ (14/5 : ℝ),?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have pos : 0 < T := hT
    have ht := inv_pos.mpr pos
    refine ⟨fun μ => measured (Q μ) T⁻¹ / T ^ (14/5 : ℝ),?_,(b _ ht).div_const _⟩
    filter_upwards [a,trace] with μ hμ traces
    refine ⟨fun n => e μ n T⁻¹ / T ^ (14/5 : ℝ),?_,(hμ _ ht).div_const _⟩
    filter_upwards [traces,eventually_gt_atTop 0] with n hn np
    refine ⟨np,_,energy_of_trace hn pos,?_⟩
    unfold e
    ring
  · rw [show (9/5:ℝ) + 1 = 14/5 by norm_num] at c
    convert c using 2
    unfold coefficient
    ring

end
end UnsolvedTargets.BFSS
