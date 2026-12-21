import math.AbelReadings

/-!
# Two spatial directions supply a factor of the time separation

Shrink the interval in the positive averages. One unused direction
still admits all finite spatial rows with the new factor.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open LaplaceTests

variable {F : ℝ → ℝ} (c : Profile F)
include c

theorem pairs.weighted (b : pairs F) : Positive (fun t => t * F t) := by
  apply LaplaceTests.limit (l := 𝓝[>] (0:ℝ))
    (f := fun h t => h⁻¹ * ∫ x in t..t+h, x * F x)
  · filter_upwards [self_mem_nhdsWithin] with h (p : 0 < h)
    exact Positive.scale (pairs.average c b p.le) (inv_nonneg.mpr p.le)
  intro t p
  apply (c.primitive_deriv p).tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with h (q : 0 < h)
  rw [smul_eq_mul,c.primitive_diff p (add_pos p q)]

theorem triples.spatial (b : triples F) :
    Lines (fun t y => t * F (radius t y)) := by
  intro n d
  apply Positive.congr (pairs.weighted (c.lifted n d) (b n d))
  intro t _
  simp only [lift,row,Finset.mul_sum]

end
end Theory.RadialTrace
