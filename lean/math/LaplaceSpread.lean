import math.LaplaceDerivative
import math.LaplaceDensity
import math.LaplaceConvolution

/-!
# Convolution from an inverse-square time potential

The second moment of a Laplace law is positive after subtraction
of the squared threshold. If the remaining differential term has
a positive law, uniqueness gives a measure inequality.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {F G : ℝ → ℝ} {μ ν : Measure ℝ} {t a b x : ℝ}

def shiftedSquare (a x : ℝ) := x^2 - a^2

theorem squared (r : Represents F μ) (p : 0 ≤ a) (h : ∀ᵐ x ∂μ, a ≤ x) :
    Represents (fun t => average μ 2 t - a^2 * F t) (weighted μ (shiftedSquare a)) := by
  refine weighting r.support (by unfold shiftedSquare; fun_prop)
    (h.mono fun _ b => sub_nonneg.mpr (pow_le_pow_left₀ p b _)) (fun t q => ?_) (fun t q => ?_)
  · simpa only [shiftedSquare,sub_mul] using!
      (r.average_finite 2 q).sub ((r.finite _ q).const_mul (a^2))
  simp only [average,shiftedSquare,sub_mul,r.value _ q,← integral_const_mul]
  rw [integral_sub (r.average_finite 2 q) ((r.finite _ q).const_mul _)]

theorem decomposition {c : ℝ} (r : Represents F μ) (p : 0 ≤ a)
    (h : ∀ᵐ x ∂μ, a ≤ x) (u : 0 ≤ c) (s : Represents G ν)
    (e : ∀ t, 0 < t → average μ 2 t - a^2*F t = G t + F t * (c/t^2)) :
    weighted μ (shiftedSquare a) = ν + (μ ∗ linear c) :=
  discrete_unique (squared r p h) (s.add (r.convolution (linear_transform u)))
    (fun _ => e _ (by positivity))

theorem convolution_bound {c : ℝ} (r : Represents F μ) (p : 0 ≤ a)
    (h : ∀ᵐ x ∂μ, a ≤ x) (u : 0 ≤ c) (s : Positive G)
    (e : ∀ t, 0 < t → average μ 2 t - a^2*F t = G t + F t * (c/t^2)) :
    μ ∗ linear c ≤ weighted μ (shiftedSquare a) := by
  obtain ⟨ν,v⟩ := represent s
  rw [decomposition r p h u v e]
  exact Measure.le_iff'.mpr fun _ => le_add_self

end
end Theory.LaplaceTests
