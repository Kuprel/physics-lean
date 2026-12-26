import Mathlib
import math.Irreducible

/-!
# The Gaussian idempotent for the Weyl product

Lebesgue measure is normalized in orthonormal coordinates. The alternating
form is defined by an orthogonal skew map. All scalar factors are complex
so that they act directly on a unitary representation.
-/
namespace Theory.Weyl
open MeasureTheory Complex
open scoped InnerProductSpace Real ComplexConjugate
noncomputable section

structure Frame (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  J : V ≃ₗᵢ[ℝ] V
  skew : ∀ x y, ⟪J x,y⟫_ℝ = -⟪J y,x⟫_ℝ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (F : Frame V)

def gaussian (z : V) := exp ((-(π : ℂ)/2) * ↑(‖z‖^2 : ℝ))

def phase (a b : V) := exp (↑(π * ⟪F.J a,b⟫_ℝ) * I)

theorem diag (a : V) : ⟪F.J a,a⟫_ℝ = 0 := by linarith [F.skew a a]

@[simp] theorem phase_norm (a b : V) : ‖phase F a b‖ = 1 := norm_exp_ofReal_mul_I _

@[simp] theorem phase_inv (a : V) : phase F (-a) a = 1 := by
  simp [phase, inner_neg_left,diag]

omit [InnerProductSpace ℝ V] in
@[simp] theorem gaussian_zero : gaussian (0 : V) = 1 := by simp [gaussian]

omit [InnerProductSpace ℝ V] in
@[simp] theorem gaussian_neg (x : V) : gaussian (-x) = gaussian x := by simp [gaussian]

omit [InnerProductSpace ℝ V] in
@[simp] theorem gaussian_real (x : V) : conj (gaussian x) = gaussian x := by
  simp [gaussian,← exp_conj,show conj (2 : ℂ) = 2 from map_ofNat _ _]

omit [InnerProductSpace ℝ V] in
theorem continuous_gaussian : Continuous (gaussian (V := V)) := by
  unfold gaussian
  fun_prop

theorem continuous_phase : Continuous (Function.uncurry (phase F)) := by
  unfold Function.uncurry phase
  fun_prop

private theorem skew_shift (u b a : V) :
    let z := u + (1/2 : ℝ) • (b-a)
    ⟪F.J z,a⟫_ℝ + ⟪F.J (z+a), b-(z+a)⟫_ℝ = -⟪F.J (b+a),u⟫_ℝ := by
  intro z
  rw [inner_sub_right,diag,sub_zero]
  simp only [z,map_add,map_smul,map_sub,inner_add_left,inner_sub_left,real_inner_smul_left,
    diag,F.skew u a,F.skew u b,F.skew a b]
  ring

private theorem norm_shift (u b a : V) :
    let z := u + (1/2 : ℝ) • (b-a)
    ‖z‖^2 + ‖b-(z+a)‖^2 =
      2 * ‖u‖^2 + ‖a‖^2 + ‖b‖^2 - ‖b+a‖^2/2 := by
  intro z
  have eq : b-(z+a) = (1/2 : ℝ) • (b-a) - u := by unfold z; module
  rw [eq, norm_sub_rev]
  simp only [z,norm_add_sq_real,norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

def kernel (a b z : V) :=
  gaussian z * gaussian (b-(z+a)) * phase F z a * phase F (z+a) (b-(z+a))

private theorem square (a b u : V) :
    kernel F a b (u + (1/2 : ℝ) • (b-a)) =
      (gaussian a * gaussian b * exp (π * ↑(‖b+a‖^2 : ℝ) / 4)) *
        exp (-(π : ℂ) * ‖u‖^2 + (-(π : ℂ) * I) * ⟪F.J (b+a),u⟫_ℝ) := by
  have hn := congrArg Complex.ofReal (norm_shift u b a)
  have hs := congrArg Complex.ofReal (skew_shift F u b a)
  simp only [ofReal_add,ofReal_sub,ofReal_mul,ofReal_div,ofReal_pow,ofReal_ofNat,
    ofReal_neg] at hn hs
  simp only [kernel,gaussian,phase,← exp_add,ofReal_mul,ofReal_pow]
  congr 1
  linear_combination - (π : ℂ) / 2 * hn + (π : ℂ) * I * hs

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem gaussian_integrable : Integrable (gaussian (V := V)) := by
  have h : 0 < ((π : ℂ)/2).re := by simp; positivity
  unfold gaussian
  simpa [neg_div] using
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add h 0 (0 : V)

/-- Integrating the two Weyl multipliers against the Gaussian gives the
same Gaussian times a scalar, with no dimension-dependent prefactor. -/
theorem kernel_integral (a b : V) :
    (∫ z, kernel F a b z) = gaussian a * gaussian b := by
  rw [← integral_add_right_eq_self (kernel F a b) ((1/2 : ℝ) • (b-a))]
  simp_rw [square]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (show 0 < (π : ℂ).re from Real.pi_pos), LinearIsometryEquiv.norm_map]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_self hp,one_cpow,one_mul,mul_assoc (gaussian a * gaussian b), ← exp_add,
    ofReal_pow]
  suffices h : (π : ℂ) * ‖b+a‖^2 / 4 + (-(π : ℂ)*I)^2 * ‖b+a‖^2 / (4 * π) = 0 by
    rw [h,exp_zero,mul_one]
  rw [mul_pow,I_sq]
  field_simp
  ring

end
end Theory.Weyl
