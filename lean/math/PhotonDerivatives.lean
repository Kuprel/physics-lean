import math.PhotonCausality

/-!
# Differentiating the spacetime tests

A momentum coordinate becomes a real directional derivative of a Schwartz
test. The metric on the direction compensates the Fourier pairing's
Lorentzian sign. This lets us move two momentum factors to opposite tests
without differentiating a singular spacetime kernel.
-/
namespace Theory.MaxwellReadings.LightKernel
noncomputable section
open SpinFrame Matrix SchwartzMap FourierTransform LineDeriv
open scoped SchwartzMap Real FourierTransform RealInnerProductSpace LineDeriv

def direction (i : Fin 4) : Four := Gauge.metric *ᵥ Pi.single i 1

theorem coordinate_pair (i : Fin 4) (q : Four) :
    -2 * π * ⟪coordinate.symm (direction i),frequency q⟫ = q i := by
  rw [frequency_pairing]
  change q ⬝ᵥ (Gauge.metric *ᵥ (Gauge.metric *ᵥ Pi.single i 1)) = q i
  rw [mulVec_mulVec,Wigner.metric_mul_metric,one_mulVec,dotProduct_single,mul_one]

theorem symbol_derivative (f : Scalar) (i : Fin 4) (q : Four) :
    symbol (slope (direction i) f) q = -Complex.I * (q i : ℂ) * symbol f q := by
  let u := coordinate.symm (direction i)
  let p := compCLMOfContinuousLinearEquiv ℂ coordinate f
  have hd : compCLMOfContinuousLinearEquiv ℂ coordinate (slope (direction i) f) =
      ∂_{u} p := by
    unfold p
    rw [lineDerivOp_compCLMOfContinuousLinearEquiv]
    simp only [u,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hh : (inner ℝ · u).HasTemperateGrowth := ((innerSL ℝ).flip u).hasTemperateGrowth
  change 𝓕 (compCLMOfContinuousLinearEquiv ℂ coordinate (slope (direction i) f))
    (frequency q) = -Complex.I * (q i : ℂ) * 𝓕 p (frequency q)
  rw [hd,fourier_lineDerivOp_eq,_root_.smul_apply,smulLeftCLM_apply_apply hh,
    real_inner_comm,Complex.real_smul,smul_eq_mul,← coordinate_pair i q]
  push_cast
  unfold u
  ring

end
end Theory.MaxwellReadings.LightKernel
