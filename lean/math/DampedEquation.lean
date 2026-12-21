import math.DampedEdge
import math.LaplaceDerivative
import math.EnergyFields

/-!
# The radial equation for an arbitrary matched energy

After removing the first derivative, the remaining force is a
positive mixture, even after subtracting the squared threshold.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

def forceExcess (A : Data) (t : ℝ) := factor t * (A.L t - A.rate^2*A.Y t)

def current (A : Data) (t : ℝ) := factor t * (A.X t - 7/(2*t)*A.Y t)

theorem reduced_diff (A : Data) (p : 0 < t) :
    HasDerivAt (reduced A) (-current A t) t := by
  refine ((factor_diff p).mul (A.dy t p)).congr_deriv ?_
  rw [current]
  ring

theorem current_diff (A : Data) (p : 0 < t) :
    HasDerivAt (current A) (-(factor t*A.L t + reduced A t * (35/4/t^2))) t := by
  have e := (hasDerivAt_const t (7:ℝ)).div ((hasDerivAt_id' t).const_mul 2) (by positivity)
  refine ((factor_diff p).mul ((A.dx t p).sub (e.mul (A.dy t p)))).congr_deriv ?_
  simp only [reduced,Pi.div_apply,Pi.sub_apply,Pi.mul_apply]
  field_simp
  ring

theorem current_eq (r : Represents (reduced A) ν) (p : 0 < t) :
    current A t = average ν 1 t :=
  neg_injective ((reduced_diff A p).unique (r.derivative p))

theorem second_eq (r : Represents (reduced A) ν) (p : 0 < t) :
    average ν 2 t - A.rate^2 * reduced A t = forceExcess A t + reduced A t * (35/4/t^2) := by
  have e : current A =ᶠ[𝓝 t] average ν 1 := by
    filter_upwards [lt_mem_nhds p] with u v using current_eq r v
  have w := neg_injective ((current_diff A p).unique ((r.differentiate 1 p).congr_of_eventuallyEq e))
  rw [← w,forceExcess,reduced]
  ring

theorem force_positive (d : Sixth A) (a : MassUV.Law (scalar A) μ) :
    Positive (forceExcess A) := by
  intro ι s t c p h
  let y (i : ι) (m : ℝ) := m^2*kernel 2 (t i) m - A.rate^2*kernel 2 (t i) m
  have j (i : ι) (v : i ∈ s) : Integrable (y i) μ :=
    (moment_finite a 2 2 (p i v)).sub ((kernel_finite a 2 (p i v)).const_mul _)
  have e (i : ι) (v : i ∈ s) : c i*forceExcess A (t i) =
      ∫ m, c i*(factor (t i)*y i m) ∂μ := by
    unfold y
    rw [integral_const_mul,integral_const_mul,integral_sub (moment_finite a 2 2 (p i v))
      ((kernel_finite a 2 (p i v)).const_mul _),integral_const_mul,forceExcess,
      d.laplacian a (p i v),d.inversion a (p i v),moment,RadialShell.total]
  rw [Finset.sum_congr rfl e,← integral_finsetSum _ (fun i v => ((j i v).const_mul _).const_mul _)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [MassLaplace.supported.mp (d.support a)] with m q
  have u := sub_nonneg.mpr (pow_le_pow_left₀ A.rate_nonneg q 2)
  refine (mul_nonneg u (wave_positive (A.rate_nonneg.trans q) s t c p h)).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold wave y; ring

end
end Theory.DampedRadial
