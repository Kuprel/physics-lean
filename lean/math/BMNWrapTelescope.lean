import math.BMNWrapWeights
import math.BMNBESKernel

/-!
# Cancellation between successive virtual charges
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Filter Topology MeasureTheory Real Finset

def boundary (q : ℝ) := 2*stair q+tip q-tip (q+1)
def contribution (m : ℕ) := (∫ x, mirror ((m:ℝ)+1) x)/(2*π)

theorem boundary_zero : boundary 0 = 324 := by norm_num [boundary,tip,stair,link,depth]

theorem tip_limit : Tendsto tip atTop (𝓝 0) := by
  have a := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have d := (a.const_mul 1296).div ((a.pow 2).const_add 3) (by norm_num)
  norm_num at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Pi.div_apply]
  unfold tip depth
  field_simp

theorem stair_limit : Tendsto stair atTop (𝓝 0) := by
  have p : Tendsto link atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro q
    unfold link
    change q ≤ _
    nlinarith [sq_nonneg (q+1)]
  have d := p.inv_tendsto_atTop
  unfold stair
  simpa [div_eq_mul_inv,← inv_pow] using!
    ((((d.const_mul (-1296)).add ((d.pow 2).const_mul 3240)).sub
      ((d.pow 3).const_mul 1944)).add ((d.pow 4).const_mul 324))

theorem boundary_limit : Tendsto boundary atTop (𝓝 0) := by
  unfold boundary
  simpa only [mul_zero,add_zero,sub_zero,Function.comp_def,id_eq] using
    ((stair_limit.const_mul 2).add tip_limit).sub
      (tip_limit.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))

theorem telescope (q : ℝ) :
    middleMass (q+1)+sideMass (q+1)-sideMass (-(q+1)) =
      boundary q-boundary (q+1)+864/(q+1)^3-1440/(q+1)^5 := by
  have h : stair (-(q+1)) = stair q := by
    have k : link (-(q+1)) = link q := by unfold link; ring
    simp only [stair,k]
  have v (q : ℝ) : tip (-q) = -tip q := by simp [tip,depth,neg_div]
  rw [middleMass,sideMass,sideMass,h,show -(q+1)+1 = -q by ring,v,v]
  unfold boundary
  ring

end
end Theory.PlaneWave.Wrapping
