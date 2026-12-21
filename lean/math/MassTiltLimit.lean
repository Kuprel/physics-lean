import math.MassNearFar
import math.MassTilt

/-!
# Leading scalar behavior with or without an endpoint atom

Divide by the full Laplace transform. This retains the effect of an
arbitrary distribution of mass near the first support point.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real MassProfile

variable {F L : ℝ → ℝ} {μ : Measure ℝ} {m x t s a b : ℝ}

theorem Law.asymptotic (d : Law F μ) (r : LaplaceTests.Represents L μ)
    (p : 0 ≤ m) (v : μ (Iio m) = 0) (e : m ∈ μ.support) :
    Tendsto (fun t => t*√t*F t/L t) atTop (𝓝 (profile m 0)) := by
  refine tendsto_order.mpr ⟨fun b h => ?_,fun b h => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with t q
    refine h.trans_le ((le_div_iff₀ (endpoint_pos r e q)).mpr ?_)
    rw [mul_comm]
    exact d.ratio_lower r p v q
  obtain ⟨x,s,a,k,l,w⟩ := near_below p h
  have j := ((tilt r e a).mul_const (F 1)).const_add (profile x s)
  rw [zero_mul,add_zero] at j
  filter_upwards [eventually_ge_atTop 1,tendsto_inv_atTop_zero.eventually_le_const k,
    j.eventually (gt_mem_nhds w)] with t q u z
  have y := endpoint_pos r e q
  apply lt_of_le_of_lt _ z
  rw [div_le_iff₀ y]
  refine (d.ratio_upper r x u l q).trans_eq ?_
  field_simp

end
end Theory.MassUV
