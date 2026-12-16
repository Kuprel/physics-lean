import FromAxioms.ResetDerivative
import FromAxioms.ResetFlux

/-!
# From replacing one occupation to its point-split stress

If p projects onto the normalized pulse, the new covariance is
(1−p) P (1−p) + b p. Subtracting P gives two cross terms and a
real multiple of p. Leave the real part of P applied to the pulse
arbitrary. It cancels before either differentiation or taking limits.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def seaPulse (K r : ℝ → ℝ) (v : ℝ) : ℂ :=
  r v - (smear K pulse v : ℂ) * Complex.I

/-- r is the real part of P times the unnormalized mode and c is
the vacuum occupation in that mode. -/
def changeKernel (K r : ℝ → ℝ) (c b v w : ℝ) : ℂ :=
  ((↑(c+b) : ℂ) * pulse v * pulse w -
    pulse v * conj (seaPulse K r w) - seaPulse K r v * pulse w) / mass

theorem odd_part (K r : ℝ → ℝ) (c b v w : ℝ) :
    (changeKernel K r c b v w).im =
      (smear K pulse v * pulse w - pulse v * smear K pulse w) / mass := by
  simp [changeKernel,seaPulse]
  ring

def stress (K r : ℝ → ℝ) (c b v : ℝ) :=
  deriv (fun t => (changeKernel K r c b (v+t/2) (v-t/2)).im) 0

theorem differentiated {K : ℝ → ℝ} (hk : Continuous K) (r : ℝ → ℝ)
    (c b : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => (changeKernel K r c b (v+t/2) (v-t/2)).im)
      ((smear K rate v * pulse v - rate v * smear K pulse v) / mass) 0 := by
  have hi := (hasDerivAt_id' (0:ℝ)).div_const 2
  have hp : HasDerivAt (fun t => v+t/2) (1/2) 0 := hi.const_add v
  have hm : HasDerivAt (fun t => v-t/2) (-(1/2)) 0 := hi.const_sub v
  have hap : HasDerivAt (smear K pulse) (smear K rate v) (v+0/2) := by
    simpa using smear_deriv hk hv
  have ham : HasDerivAt (smear K pulse) (smear K rate v) (v-0/2) := by
    simpa using smear_deriv hk hv
  have hfp : HasDerivAt pulse (rate v) (v+0/2) := by simpa using pulse_rate v
  have hfm : HasDerivAt pulse (rate v) (v-0/2) := by simpa using pulse_rate v
  simp_rw [odd_part]
  apply ((((hap.comp 0 hp).mul (hfm.comp 0 hm)).sub
    ((hfp.comp 0 hp).mul (ham.comp 0 hm))).div_const mass).congr_deriv
  simp only [Function.comp_apply,zero_div,add_zero,sub_zero]
  ring

theorem stress_formula {K : ℝ → ℝ} (hk : Continuous K) (r : ℝ → ℝ)
    (c b : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    stress K r c b v = (∫ w in (0:ℝ)..1, K (v-w) * wedge v w) / mass := by
  have hc : Continuous (fun w => K (v-w)) := hk.comp (continuous_const.sub continuous_id)
  have ha : Continuous (fun w => K (v-w)*rate w*pulse v) :=
    (hc.mul rate_cont).mul continuous_const
  have hb : Continuous (fun w => rate v*(K (v-w)*pulse w)) :=
    continuous_const.mul (hc.mul pulse_cont)
  rw [stress,(differentiated hk r c b hv).deriv,smear,smear,
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro w _
  dsimp only [wedge,Pi.sub_apply]
  ring

/-- For every occupation, including a mixture of the two messages,
the regulated stress tends to the same continuous function. -/
theorem reset_limit (R : ℝ) (r : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (b : ℝ) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) :
    Tendsto (fun d => stress (regular R d) (r d) (c d) b v) (𝓝[>] 0) (𝓝 (flux R v)) := by
  apply (remove R hv).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (stress_formula (regular_cont R hd) (r d) (c d) b hv).symm


end
end FromAxioms.LocalReset
