import math.EventSphericalSky

/-!
# An angular radius from a set of directions

Two descriptions of the same proper cap give the same squared
sine of the opening angle, even when neither center is supplied.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Set Orbital

private theorem perpendicular (u : Sky) : ∃ v : Sky, u.dot v = 0 := by
  by_cases m : u.x^2+u.y^2 = 0
  · have x : u.x = 0 := by nlinarith [sq_nonneg u.y]
    exact ⟨⟨1,0,0,by norm_num⟩,by simp [Sky.dot,x]⟩
  have k := lt_of_le_of_ne (add_nonneg (sq_nonneg u.x) (sq_nonneg u.y)) (Ne.symm m)
  have b := sqrt_pos.mpr k
  refine ⟨⟨-u.y/√(u.x^2+u.y^2),u.x/√(u.x^2+u.y^2),0,?_⟩,?_⟩
  · rw [div_pow,div_pow,neg_sq,← add_div,sq_sqrt k.le,add_comm (u.y^2),div_self m]
    norm_num
  · change u.x*(-u.y/√(u.x^2+u.y^2)) + u.y*(u.x/√(u.x^2+u.y^2)) + u.h*0 = 0
    field_simp
    ring

private theorem dot_bound (u v : Sky) : u.dot v ≤ 1 := by
  unfold Sky.dot
  linarith only [u.unit,v.unit,sq_nonneg (u.x-v.x),sq_nonneg (u.y-v.y),sq_nonneg (u.h-v.h)]

private def edgePoint (u v : Sky) (p : u.dot v = 0) (t : ℝ) : Sky where
  x := u.x*cos t+v.x*sin t
  y := u.y*cos t+v.y*sin t
  h := u.h*cos t+v.h*sin t
  unit := by
    rw [Sky.dot] at p
    linear_combination cos t^2*u.unit + sin t^2*v.unit + 2*cos t*sin t*p + sin_sq_add_cos_sq t

private theorem boundary (u v : Sky) (p : u.dot v = 0) (t : ℝ) :
    u.dot (edgePoint u v p t) = cos t := by
  simp only [Sky.dot,edgePoint]
  have e : u.x*v.x + u.y*v.y + u.h*v.h = 0 := p
  linear_combination cos t*u.unit + sin t*e

private theorem cap_inclusion {u w : Sky} {α β : ℝ} (h : α ∈ Ioo 0 (π/2))
    (f : ∀ v, cos α ≤ u.dot v → cos β ≤ w.dot v) : cos β ≤ cos α := by
  obtain ⟨v,p⟩ := perpendicular u
  have a := f _ (boundary u v p α).ge
  have b := f (edgePoint u v p (-α)) (by rw [boundary,cos_neg])
  have q := cos_pos_of_mem_Ioo (show α ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [h.1,pi_pos],h.2⟩)
  have k := mul_le_mul_of_nonneg_right (dot_bound w u) q.le
  simp only [Sky.dot,edgePoint,cos_neg,sin_neg] at a b k
  linarith only [a,b,k]

theorem Cap.unique {pass : Sky → Prop} {x y : ℝ} (a : Cap pass x) (b : Cap pass y) :
    x = y := by
  obtain ⟨u,α,h,rfl,p⟩ := a
  obtain ⟨w,β,k,rfl,q⟩ := b
  have e := cap_inclusion h (u:=u) (w:=w) (β:=β) (fun v z => (q v).mp ((p v).mpr z))
  have d := cap_inclusion k (u:=w) (w:=u) (β:=α) (fun v z => (p v).mp ((q v).mpr z))
  rw [sin_sq,sin_sq,le_antisymm e d]

end
end Theory.EventGeometry.Spherical
