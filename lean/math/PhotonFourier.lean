import math.PhotonTests

/-!
# Restricting the Schwartz Fourier transform to the photon shell

The sign and factor of 2π are fixed by the spacetime integral in
the definition of the Maxwell amplitude. Affine frame changes preserve
volume. A translation gives the same phase for both polarizations.
-/
namespace Theory
noncomputable section
open MeasureTheory SpinFrame SpinPoincare Matrix
open scoped SchwartzMap FourierTransform Real RealInnerProductSpace

namespace SpinPoincare

theorem event_volume (g : Lifted) : MeasurePreserving (event g) volume volume := by
  have linear : MeasurePreserving (Matrix.toLin' (spinFrames g.linear)) volume volume := by
    refine ⟨(frameMap g).continuous.measurable,?_⟩
    have h : (spinFrames g.linear).det = 1 := SpinFrame.proper g.linear
    rw [Matrix.toLin'_apply',Real.map_matrix_volume_pi_eq_smul_volume_pi (h.trans_ne one_ne_zero),h]
    simp
  exact (measurePreserving_add_left volume g.shift).comp linear

def eventEquiv (g : Lifted) : Four ≃ᵐ Four where
  toFun := event g
  invFun := event g⁻¹
  left_inv := event_inverse g
  right_inv x := by rw [← event_mul,mul_inv_cancel,event_one]
  measurable_toFun := (event_volume g).measurable
  measurable_invFun := (event_volume g⁻¹).measurable

theorem integral_event (g : Lifted) (u : Four → ℂ) :
    (∫ x, u (event g x)) = ∫ x, u x :=
  MeasurePreserving.integral_comp' (f := eventEquiv g) (event_volume g) u

end SpinPoincare

namespace MaxwellReadings

abbrev Space := EuclideanSpace ℝ (Fin 4)

def coordinate : Space ≃L[ℝ] Four :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

def frequency (k : Four) : Space :=
  (-(2 * π)⁻¹ : ℝ) • coordinate.symm (k ᵥ* Gauge.metric)

theorem frequency_pairing (k : Four) (x : Space) :
    -2 * π * ⟪x,frequency k⟫ = k ⬝ᵥ (Gauge.metric *ᵥ x.ofLp) := by
  rw [frequency,real_inner_smul_right,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_mulVec]
  simp only [coordinate,PiLp.continuousLinearEquiv_symm_apply,WithLp.ofLp_toLp,star_trivial]
  field_simp

def spectrum : 𝓢(Four, ℂ) →L[ℂ] 𝓢(Space, ℂ) :=
  (SchwartzMap.fourierTransformCLM ℂ).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coordinate)

def symbol (f : 𝓢(Four, ℂ)) (k : Four) := spectrum f (frequency k)

def character (k x : Four) := Complex.exp ((((k ⬝ᵥ (Gauge.metric *ᵥ x)) : ℝ) : ℂ) * Complex.I)

theorem symbol_integral (f : 𝓢(Four, ℂ)) (k : Four) :
    symbol f k = ∫ x, f x * character k x := by
  change (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coordinate f)) (frequency k) = _
  rw [SchwartzMap.fourier_coe,Real.fourier_eq',
    ← (PiLp.volume_preserving_ofLp (Fin 4)).integral_comp
      (MeasurableEquiv.toLp 2 Four).symm.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  rw [frequency_pairing,smul_eq_mul,mul_comm]
  rfl

theorem character_event (g : Lifted) (k x : Four) :
    character (frameMap g k) (event g x) = character (frameMap g k) g.shift * character k x := by
  have h : frameMap g k ⬝ᵥ (Gauge.metric *ᵥ (spinFrames g.linear *ᵥ x)) =
      k ⬝ᵥ (Gauge.metric *ᵥ x) := by
    change matrix g.linear *ᵥ k ⬝ᵥ (Gauge.metric *ᵥ (matrix g.linear *ᵥ x)) = _
    rw [← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
      (SpinFrame.frame g.linear).eq]
  rw [event,character,Matrix.mulVec_add,dotProduct_add,h,Complex.ofReal_add,
    add_mul,Complex.exp_add]
  rfl

theorem symbol_pull (g : Lifted) (f : 𝓢(Four, ℂ)) (k : Four) :
    symbol (pull g f) (frameMap g k) = character (frameMap g k) g.shift * symbol f k := by
  rw [symbol_integral,symbol_integral,← integral_event g,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [pull_eval,event_inverse,character_event]
  ring

def cone (p : Point) : Four := MassiveModes.momentum 0 (SpinorPackets.angle p) p.1

theorem cone_continuous : Continuous cone := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cone,MassiveModes.momentum,SpinorPackets.angle,SpectralBoost.energy] <;>
    fun_prop

theorem frequency_continuous : Continuous frequency := by
  unfold frequency
  fun_prop

def testMatrix (f : Test) (b : Bool) (k : Four) : Mat :=
  of fun i j => symbol (f b i j) k

theorem shell_matrix (f : Test) (b : Bool) (p : Point) :
    fourier f b 1 p = testMatrix f b (cone p) := by
  ext i j
  simp [fourier,testMatrix,symbol_integral,cone,character]

theorem symbol_sum {I : Type*} (s : Finset I) (f : I → 𝓢(Four, ℂ)) (k : Four) :
    symbol (∑ i ∈ s, f i) k = ∑ i ∈ s, symbol (f i) k := by
  simp [symbol,map_sum,_root_.sum_apply]

theorem symbol_smul (z : ℂ) (f : 𝓢(Four, ℂ)) (k : Four) :
    symbol (z • f) k = z * symbol f k := by
  simp [symbol,_root_.smul_apply]

theorem transform_matrix (g : Lifted) (f : Test) (b : Bool) (k : Four) :
    testMatrix (testAction g f) b (frameMap g k) =
      character (frameMap g k) g.shift •
        ((spin g⁻¹ b)ᵀ * testMatrix f b k * spin g⁻¹ b) := by
  change testMatrix (transportTest g f) _ _ = _
  ext i j
  simp only [testMatrix,of_apply,transportTest,symbol_sum,symbol_smul,symbol_pull,
    Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,transpose_apply]
  apply Finset.sum_congr rfl
  intro l _
  exact Finset.sum_congr rfl fun a _ => by ring

end MaxwellReadings
end
end Theory
