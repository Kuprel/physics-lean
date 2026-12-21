import math.DampedSystem
import math.EnergyInversion
import math.MassThree

/-!
# Damped energy readings are positive Laplace transforms

The positivity tests involve only finite sums of readings, so they
pass through the integral over mass without a moment at time zero.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ}

def reduced (A : Data) (t : ℝ) := factor t * A.Y t

theorem mixture (a : MassUV.Law F μ) (k : ℕ) :
    Positive (fun t => factor t * moment μ k 2 t) := by
  intro ι s t c p h
  have e (i) (_ : i ∈ s) : c i*(factor (t i)*moment μ k 2 (t i)) =
      ∫ m, c i*(factor (t i)*(m^k*kernel 2 (t i) m)) ∂μ := by
    rw [integral_const_mul,integral_const_mul,moment]
  rw [Finset.sum_congr rfl e,← integral_finsetSum _ (fun i v =>
    ((moment_finite a k 2 (p i v)).const_mul _).const_mul _)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [MassLaplace.supported.mp a.support] with m q
  refine (mul_nonneg (pow_nonneg q k) (wave_positive q s t c p h)).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [wave]; ring

theorem reduced_positive (d : Sixth A) (a : MassUV.Law (scalar A) μ) : Positive (reduced A) := by
  refine (mixture a 0).congr fun t p => ?_
  rw [reduced,moment_zero,d.inversion a p]

theorem reduced_measure (d : Sixth A) (a : MassUV.Law (scalar A) μ) :
    ∃ ν, Represents (reduced A) ν := represent (reduced_positive d a)

theorem tilt (r : Represents F ν) (b : ν (Iio m) = 0) :
    Positive (fun t => exp (m*t)*F t) := by
  intro ι s t c p h
  have e (i) (q : i ∈ s) : c i*(exp (m*t i)*F (t i)) =
      ∫ x, c i*(exp (m*t i)*exp (-t i*x)) ∂ν := by
    rw [integral_const_mul,integral_const_mul,r.value _ (p _ q)]
  rw [Finset.sum_congr rfl e,← integral_finsetSum _ (fun i v =>
    ((r.finite _ (p i v)).const_mul _).const_mul _)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [MassLaplace.supported.mp b] with x q
  refine (h _ (sub_nonneg.mpr q)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [← exp_add,show -t i*(x-m) = m*t i + -t i*x by ring]

end
end Theory.DampedRadial
