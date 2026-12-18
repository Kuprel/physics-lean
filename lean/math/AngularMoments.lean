import math.SolidAngle

/-! # The quadratic and quartic angular moment tensors by polarization -/
namespace Theory.SolidAngle
open Real
open scoped RealInnerProductSpace
noncomputable section

theorem bilinear (u v : V) :
    average (lin u * lin v) = ⟪u,v⟫ / 3 := by
  have e := second (u+v)
  rw [map_add,show (lin u + lin v)^2 = lin u ^2 + lin v ^2 + (lin u * lin v + lin u * lin v)
    by ring, map_add, map_add, map_add, second, second, inner_add_left, inner_add_right,
    inner_add_right, real_inner_comm u v] at e
  linarith

def k := average (n 0 ^ 4) / 3

theorem fourth (v : V) : average (lin v ^ 4) = 3*k * ⟪v,v⟫^2 := by
  rw [moment,real_inner_self_eq_norm_sq,k]
  ring

theorem two_pairs (u v : V) :
    average (lin u ^ 2 * lin v ^ 2) = k * (⟪u,u⟫ * ⟪v,v⟫ + 2 * ⟪u,v⟫^2) := by
  have e : lin (u+v)^4 + lin (u-v)^4 =
      (2:ℝ) • (lin u^4 + lin v^4) + (12:ℝ) • (lin u^2 * lin v^2) := by
    rw [map_add,map_sub]
    ext x
    simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.pow_apply,
      ContinuousMap.smul_apply,ContinuousMap.mul_apply, smul_eq_mul]
    ring
  have h := congrArg average e
  simp only [map_add average,map_smul average, fourth,smul_eq_mul,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,real_inner_comm u v] at h
  linear_combination -h/12

theorem one_pair (u v w : V) :
    average (lin u * lin v * lin w ^ 2) =
      k * (⟪u,v⟫ * ⟪w,w⟫ + 2 * ⟪u,w⟫ * ⟪v,w⟫) := by
  have e := two_pairs (u+v) w
  rw [map_add, show (lin u + lin v)^2 * lin w^2 =
      lin u^2 * lin w^2 + lin v^2 * lin w^2 +
      (lin u*lin v*lin w^2 + lin u*lin v*lin w^2) by ring] at e
  simp only [map_add,two_pairs,inner_add_left,inner_add_right,real_inner_comm u v] at e
  linear_combination e/2

theorem polar (u v w z : V) :
    average (lin u * lin v * (lin w * lin z)) =
      k * (⟪u,v⟫*⟪w,z⟫ + ⟪u,w⟫*⟪v,z⟫ + ⟪u,z⟫*⟪v,w⟫) := by
  have e := one_pair u v (w+z)
  rw [map_add, show lin u * lin v * (lin w + lin z)^2 =
    lin u*lin v*lin w^2 + lin u*lin v*lin z^2 +
      (lin u*lin v*(lin w*lin z) + lin u*lin v*(lin w*lin z)) by ring] at e
  simp only [map_add,one_pair,inner_add_left,inner_add_right,real_inner_comm w z] at e
  linear_combination e/2

def δ (i j : Fin 3) : ℝ := if i = j then 1 else 0

theorem inner_axis (i j : Fin 3) : ⟪axis i,axis j⟫ = δ i j := by
  simp [axis,EuclideanSpace.inner_single_left,δ]

theorem pair (i j : Fin 3) : average (n i * n j) = δ i j / 3 := by
  rw [n,n,bilinear,inner_axis]

theorem scale : k = 1/15 := by
  have h := congrArg (fun z => average (n 0^2 * z)) length
  simp only [Finset.mul_sum,map_sum,mul_one,n,two_pairs,second,inner_axis] at h
  norm_num [Fin.sum_univ_three,δ,show (0 : Fin 3) ≠ 2 by decide] at h
  linarith

theorem four (i j l m : Fin 3) : average (n i * n j * (n l * n m)) =
    (δ i j*δ l m + δ i l*δ j m + δ i m*δ j l)/15 := by
  simp only [n,polar,inner_axis,scale]
  ring

end
end Theory.SolidAngle
