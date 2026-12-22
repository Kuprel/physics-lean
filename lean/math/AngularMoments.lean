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

def δ (i j : Fin 3) : ℝ := if i = j then 1 else 0

theorem inner_axis (i j : Fin 3) : ⟪axis i,axis j⟫ = δ i j := by
  simp [axis,EuclideanSpace.inner_single_left,δ]

theorem pair (i j : Fin 3) : average (n i * n j) = δ i j / 3 := by
  rw [n,n,bilinear,inner_axis]

end
end Theory.SolidAngle
