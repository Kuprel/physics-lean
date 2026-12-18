import math.JointMomentum

/-!
# Spectral hyperplanes and invariant rays

For a strongly continuous representation of translations, projection
onto one level of a momentum functional gives an eigenvector for every
translation along that line. The result includes the zero vector.
-/
namespace Theory.JointMomentum
noncomputable section
open MeasureTheory TranslationAlgebra SpinFrame
open scoped ComplexConjugate InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : Action H) (L : Parameter) (s : ℝ)

theorem level : MeasurableSet {p : Four | L p = s} :=
  measurableSet_eq_fun L.continuous.measurable measurable_const

theorem eigen_of_level (x : H) (h : ∀ᵐ p ∂law T x, L p = s) (t : ℝ) :
    T.U (t • L) x = Complex.exp ((t*s : ℝ) * Complex.I) • x := by
  let c := Complex.exp ((t*s : ℝ) * Complex.I)
  have unit : c * conj c = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I,one_pow,
      Complex.ofReal_one]
  have val : ⟪x,T.U (t • L) x⟫_ℂ = c * ⟪x,x⟫_ℂ := by
    have base : ⟪x,x⟫_ℂ = charFunDual (law T x) 0 := by rw [characteristic,T.zero]
    rw [base,← characteristic,charFunDual_apply,charFunDual_apply,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h] with p hp
    simp [c,hp]
  have flip := congrArg (starRingEnd ℂ) val
  rw [inner_conj_symm,map_mul,inner_conj_symm] at flip
  change T.U (t • L) x = c • x
  rw [← sub_eq_zero,← @inner_self_eq_zero ℂ,inner_sub_left,inner_sub_right,
    inner_sub_right,(T.U _).inner_map_map,inner_smul_right,flip,inner_smul_left,val,
    inner_smul_left,inner_smul_right]
  linear_combination -⟪x,x⟫_ℂ * unit

theorem slice (x : H) (t : ℝ) :
    T.U (t • L) (P T (level L s) x) =
      Complex.exp ((t*s : ℝ) * Complex.I) • P T (level L s) x := by
  apply eigen_of_level
  change ∀ᵐ p ∂(data T).μ (MomentumProjection.part (data T) (level L s) x), L p = s
  rw [MomentumProjection.law]
  exact ae_restrict_mem (level L s)

end
end Theory.JointMomentum
