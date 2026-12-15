import Mathlib

/-!
# A regularized exponential on the compact spectrum

Write the spectral parameter as b/r. The phase alone may oscillate
at a zero of r. Multiplication by r restores joint continuity, while
multiplication by r² gives a derivative in the uniform norm. We need
the parameter to be real only where r is nonzero.
-/
namespace FromAxioms.StoneMultiplier

open Complex MeasureTheory
open scoped Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X] (r b : C(X, ℂ))

def value (t : ℝ) (x : X) : ℂ :=
  r x * Complex.exp ((-I * ((b x / r x).re : ℂ)) * (t : ℂ))

theorem norm_value (t : ℝ) (x : X) : ‖value r b t x‖ = ‖r x‖ := by
  simp [value, Complex.norm_exp]

theorem joint : Continuous (fun p : ℝ × X => value r b p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : r p.2 = 0
  · change Filter.Tendsto _ _ (𝓝 (value r b p.1 p.2))
    rw [show value r b p.1 p.2 = 0 by simp [value,h], tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_value]
    have hc := ((r.continuous.comp (continuous_snd (X := ℝ))).norm.tendsto p)
    simpa only [Function.comp_apply, h, norm_zero] using hc
  · unfold value
    fun_prop (disch := exact h)

def mode (t : ℝ) : C(X, ℂ) :=
  ⟨value r b t, (joint r b).comp (continuous_const.prodMk continuous_id)⟩

theorem continuous_mode : Continuous (mode r b) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (joint r b)

theorem mode_zero : mode r b 0 = r := by ext x : 1; simp [mode, value]

theorem mode_mul (s t : ℝ) :
    mode r b s * mode r b t = mode r b (s + t) * r := by
  ext x : 1
  simp only [ContinuousMap.mul_apply, mode, ContinuousMap.coe_mk, value, ofReal_add,
    mul_add, Complex.exp_add]
  ring

theorem mode_star (t : ℝ) : star (mode r b t) * mode r b t = star r * r := by
  ext x : 1
  have h (z : ℂ) : star z * z = ↑(‖z‖ ^ 2) := by
    rw [mul_comm, Complex.star_def, mul_conj, normSq_eq_norm_sq]
  simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, h, mode,
    ContinuousMap.coe_mk, norm_value]

/-- Real spectral values away from the missing point of the Cayley transform. -/
def RealRatio : Prop := ∀ x, r x ≠ 0 → starRingEnd ℂ (b x / r x) = b x / r x

theorem point_derivative (hr : RealRatio r b) (x : X) (t : ℝ) :
    HasDerivAt (fun u => (mode r b u * r) x) (((-I) • (mode r b t * b)) x) t := by
  by_cases h : r x = 0
  · simp [mode, value, h, hasDerivAt_const]
  · have he := Complex.conj_eq_iff_re.mp (hr x h)
    have hd := (((hasDerivAt_id' t).ofReal_comp.const_mul
      (-I * ((b x / r x).re : ℂ))).cexp.const_mul (r x)).mul_const (r x)
    apply hd.congr_deriv
    simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul, mode,
      ContinuousMap.coe_mk, value, he, ofReal_one]
    field_simp

variable [CompactSpace X]

/-- Integrate pointwise, then differentiate in C(X) with its sup norm. -/
theorem derivative (hr : RealRatio r b) :
    HasDerivAt (fun u => mode r b u * r) ((-I) • (r * b)) 0 := by
  let f : ℝ → C(X,ℂ) := fun t => (-I) • (mode r b t * b)
  have hc : Continuous f := ((continuous_mode r b).mul (continuous_const (y := b))).const_smul (-I)
  have h (t : ℝ) :
      mode r b t * r = (∫ s in (0 : ℝ)..t, f s) + mode r b 0 * r := by
    rw [← sub_eq_iff_eq_add]
    ext x : 1
    let L := ContinuousMap.evalCLM ℂ (M := ℂ) x
    change (mode r b t * r) x - (mode r b 0 * r) x = L (∫ s in (0 : ℝ)..t, f s)
    rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => point_derivative r b hr x u)
      ((L.continuous.comp hc).intervalIntegrable _ _)).symm
  have d := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [show (fun u => mode r b u * r) = _ from funext h]
  simpa only [f, mode_zero] using d.add_const (mode r b 0 * r)

end
end FromAxioms.StoneMultiplier
