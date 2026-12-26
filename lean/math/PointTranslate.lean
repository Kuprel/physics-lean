import Mathlib
import math.Irreducible

/-!
# Spectral weight of a displacement difference

A finite difference in position multiplies the diagonal measure by
two minus twice the cosine of the phase.
-/
namespace Theory.PointSpectrum
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace Classical

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

def factor (z p : V) := 2 - 2 * Real.cos ⟪p,z⟫_ℝ

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem factor_bounds (z p : V) : factor z p ∈ Icc (0:ℝ) 4 := by
  unfold factor
  constructor
  · linarith [Real.cos_le_one ⟪p,z⟫_ℝ]
  linarith [Real.neg_one_le_cos ⟪p,z⟫_ℝ]

omit [SecondCountableTopology V] in
theorem factor_measurable (z : V) : Measurable (factor z) := by
  unfold factor
  fun_prop

def differenceLaw (μ : Measure V) (z : V) :=
  μ.withDensity fun p => ENNReal.ofReal (factor z p)

omit [SecondCountableTopology V] in
theorem factor_finite (μ : Measure V) [IsFiniteMeasure μ] (z : V) :
    IsFiniteMeasure (differenceLaw μ z) := by
  have j : Integrable (factor z) μ := by
    refine (integrable_const (4:ℝ)).mono' (factor_measurable z).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (factor_bounds z p).1]
    exact (factor_bounds z p).2
  constructor
  rw [differenceLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal j (ae_of_all _ fun p => (factor_bounds z p).1)]
  exact ENNReal.ofReal_lt_top

omit [SecondCountableTopology V] in
theorem factor_average (μ : Measure V) (z : V) (f : V → ℝ) :
    ∫ p, f p ∂differenceLaw μ z = ∫ p, factor z p * f p ∂μ := by
  rw [differenceLaw,integral_withDensity_eq_integral_toReal_smul
    (factor_measurable z).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (factor_bounds z _).1,smul_eq_mul]

open Complex in
theorem difference_char (μ : Measure V) [IsFiniteMeasure μ] (z t : V) :
    charFun (differenceLaw μ z) t =
      charFun μ t - charFun μ (t+z) - (charFun μ (t-z) - charFun μ t) := by
  have j (u : V) : Integrable (fun p : V => exp (⟪p,u⟫_ℝ * I)) μ :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun _ =>
      (norm_exp_ofReal_mul_I _).le)
  simp only [charFun_apply]
  rw [differenceLaw,integral_withDensity_eq_integral_toReal_smul
    (factor_measurable z).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_sub (j t) (j _),← integral_sub (j _) (j t),
    ← integral_sub ((j _).sub' (j _)) ((j _).sub' (j _))]
  apply integral_congr_ae
  filter_upwards with p
  rw [ENNReal.toReal_ofReal (factor_bounds z p).1,real_smul,factor,ofReal_sub,
    ofReal_mul,ofReal_cos,ofReal_ofNat,Complex.cos,inner_add_right,inner_sub_right,
    ofReal_add,ofReal_sub,sub_eq_add_neg (↑⟪p,t⟫_ℝ:ℂ) _,
    add_mul _ _ I,add_mul _ _ I,
    exp_add,exp_add]
  ring

end
end Theory.PointSpectrum
