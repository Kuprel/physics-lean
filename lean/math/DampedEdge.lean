import math.DampedMixture
import math.EnergyEdge

/-!
# The threshold of the reduced energy

The transformed measure has the same least support point as the
original mass measure. Its atom there equals the scaled long-time
coefficient, including the case of a zero threshold.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open WilsonInvariant RadialEnergy MassLaplace
variable {A : Data} {μ ν : Measure ℝ} {m : ℝ}

def residueAt (A : Data) (μ : Measure ℝ) :=
  15*A.rate^2 * (μ.real {A.rate} * MassProfile.profile A.rate 0)

theorem sample_limit (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    (r : Represents (reduced A) ν) :
    Tendsto (value ν A.rate) atTop (𝓝 (residueAt A μ)) := by
  apply ((d.residue a (d.support a)).comp MassUV.late_sample).congr
  intro n
  rw [value_eq r,observations,Function.comp_apply,envelope,reduced,factor,mul_assoc]

theorem support (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    (r : Represents (reduced A) ν) :
    ν (Iio A.rate) = 0 :=
  support_of_frequent (regular_of_repr r)
    ((sample_limit d a r).eventually_le_const (lt_add_one _)).frequently

theorem atom (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    (r : Represents (reduced A) ν) :
    ν.real {A.rate} = residueAt A μ :=
  tendsto_nhds_unique (MassLaplace.residue (regular_of_repr r) (support d a r)) (sample_limit d a r)

theorem lower_bound (r : Represents (reduced A) ν) (b : ν (Iio m) = 0) : m ≤ A.rate := by
  by_contra! h
  obtain ⟨n,e⟩ := (MassUV.late_sample.eventually
    (A.lower_exponential h (value ν m 0))).exists
  have p : 1 ≤ (n+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have q := zero_lt_one.trans_le p
  have j := bound (regular_of_repr r) b n
  rw [value_eq r m n,observations,reduced,← mul_assoc] at j
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)] at e
  apply e.not_ge
  refine le_trans ?_ j
  rw [mul_assoc,mul_comm (A.Y _)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (A.pos _ q).le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ p) (one_le_sqrt.mpr p))) (exp_pos _).le

theorem threshold (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    (r : Represents (reduced A) ν) :
    ν (Iio m) = 0 ↔ m ≤ A.rate :=
  ⟨lower_bound r,fun h => measure_mono_null (Iio_subset_Iio h) (support d a r)⟩

theorem envelope_positive (d : Sixth A) (a : MassUV.Law (scalar A) μ) (h : m ≤ A.rate) :
    Positive (envelope A m) := by
  obtain ⟨ν,r⟩ := reduced_measure d a
  apply (tilt r ((threshold d a r).mpr h)).congr
  intro t _
  simp only [envelope,reduced,factor,mul_assoc]

end
end Theory.DampedRadial
