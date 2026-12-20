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
def shift := 324+864*BES.zetaSum 3-1440*BES.zetaSum 5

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

theorem charge_eq (m : ℕ) :
    contribution m = boundary m-boundary ((m:ℝ)+1) +
      864*BES.weight 3 m-1440*BES.weight 5 m := by
  rw [contribution,(single_charge (by simp : 1 ≤ (m:ℝ)+1)).value,telescope]
  unfold BES.weight
  ring

theorem finite_sum (n : ℕ) :
    ∑ m ∈ range n, contribution m = 324-boundary n +
      864*∑ m ∈ range n, BES.weight 3 m - 1440*∑ m ∈ range n, BES.weight 5 m := by
  simp only [charge_eq,sum_sub_distrib,sum_add_distrib,← mul_sum]
  have v := sum_range_sub (fun i : ℕ => boundary i) n
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,boundary_zero,sum_sub_distrib] at v
  linear_combination -v

theorem limit : Tendsto (fun n => ∑ m ∈ range n, contribution m) atTop (𝓝 shift) := by
  simp only [finite_sum]
  have p := ((boundary_limit.comp tendsto_natCast_atTop_atTop).const_sub 324).add
    ((BES.weights (p := 3) (by decide)).hasSum.tendsto_sum_nat.const_mul 864)
  rw [sub_zero] at p
  exact p.sub ((BES.weights (p := 5) (by decide)).hasSum.tendsto_sum_nat.const_mul 1440)

end
end Theory.PlaneWave.Wrapping
