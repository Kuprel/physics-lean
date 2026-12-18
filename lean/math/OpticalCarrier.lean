import math.OpticalHierarchy

/-!
# Real oscillatory factors including the powers of wavelength
-/
namespace Theory.FieldOptics
noncomputable section
open Matrix Curvature Maxwell OpticalPhase MaxwellOptics

open Real
open scoped ContDiff
variable {n : ℕ}

/-- A real quadrature with an arbitrary phase offset. -/
def oscillation (S : SmoothFn n) (ε θ : ℝ) (m : ℕ) : SmoothFn n :=
  ⟨fun x => ε^m * Real.cos (ε⁻¹ * S.val x + (θ - (m:ℝ)*(π/2))),
    contDiff_const.mul (((contDiff_const.mul (smooth_contDiff S)).add contDiff_const).cos)⟩

theorem factor_bound (S : SmoothFn n) {ε : ℝ} (hε : 0 ≤ ε) (θ : ℝ) (m) (x) :
    |sample x (oscillation S ε θ m)| ≤ ε^m := by
  change |ε^m * Real.cos _| ≤ _
  rw [abs_mul,abs_of_nonneg (pow_nonneg hε m)]
  exact mul_le_of_le_one_right (pow_nonneg hε m) (abs_cos_le_one _)

theorem oscillation_derivative (S : SmoothFn n) (ε θ : ℝ) (m) (i) (x : Pt n) :
    sample x (smoothD n i (oscillation S ε θ m)) =
    ε^m * (-Real.sin (ε⁻¹ * S.val x + (θ - (m:ℝ)*(π/2))) *
      (ε⁻¹ * sample x (grad (smoothD n) S i))) := by
  have d := (((((smooth_differentiable S x).hasFDerivAt.const_mul ε⁻¹).add_const
    (θ - (m:ℝ)*(π/2))).cos).const_mul (ε^m))
  change (smoothD n i _).val x = _ * (_ * (_ * (smoothD n i S).val x))
  rw [smoothD_apply,smoothD_apply,oscillation]
  dsimp only
  rw [d.fderiv]
  rfl

theorem sample_ext {u v : SmoothFn n} (h : ∀ x, sample x u = sample x v) : u = v :=
  Subtype.ext (funext h)

theorem real_carrier (S : SmoothFn n) {ε : ℝ} (hε : ε ≠ 0) (θ : ℝ) :
    Carrier (smoothD n) (grad (smoothD n) S) (oscillation S ε θ) := by
  constructor
  · let u : SmoothFn n := ⟨fun x => -Real.sin (ε⁻¹ * S.val x + θ) * ε⁻¹,
      (((contDiff_const.mul (smooth_contDiff S)).add contDiff_const).sin.neg).mul
        contDiff_const⟩
    refine ⟨u,fun i => ?_⟩
    apply sample_ext
    intro x
    rw [oscillation_derivative,map_mul]
    simp only [pow_zero,Nat.cast_zero,zero_mul,sub_zero,one_mul]
    rw [← mul_assoc]
    rfl
  intro m i
  apply sample_ext
  intro x
  rw [oscillation_derivative,map_mul]
  change _ = ε^m * Real.cos (ε⁻¹ * S.val x + (θ - (m:ℝ)*(π/2))) * _
  rw [Nat.cast_succ,show ε⁻¹ * S.val x + (θ - ((m:ℝ)+1)*(π/2)) =
    ε⁻¹ * S.val x + (θ - (m:ℝ)*(π/2)) - π/2 by ring,Real.sin_sub_pi_div_two,
    neg_neg,pow_succ]
  field_simp

end
end Theory.FieldOptics
