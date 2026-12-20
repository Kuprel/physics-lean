import math.BMNDiagramRatio

/-!
# Raising and transferring one unit of propagator power
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology Real

theorem raise_line (a b e : ℝ) (ha : a ≠ 0) (hr : 1-e-a ≠ 0)
    (ht : a+b-(2-e) ≠ 0) (hs : 3-2*e-a-b ≠ 0) :
    ratio (a+1) b e =
      (a+b-(2-e))*(3-2*e-a-b)/((1-e-a)*a)*ratio a b e := by
  have l (r s t x y z i j k u v : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
      t*x*y*z/(u*i*j*k)/v =
        t*s/(r*u)*(x*(r*y)*z/(i*j*(s*k))/v) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    rw [show t*s*(u⁻¹*r⁻¹)*(x*(r*y)*z*(k⁻¹*s⁻¹*(j⁻¹*i⁻¹))*v⁻¹) =
      (r*r⁻¹)*(s*s⁻¹)*(t*x*y*z*(k⁻¹*(j⁻¹*(i⁻¹*u⁻¹)))*v⁻¹) by ring]
    rw [mul_inv_cancel₀ hr,mul_inv_cancel₀ hs,one_mul,one_mul]
  unfold ratio line
  rw [show a+1+b-(2-e)=a+b-(2-e)+1 by ring,
    show 2-e-(a+1)=1-e-a by ring,show 4-2*e-(a+1)-b=3-2*e-a-b by ring,
    show 2-e-a=1-e-a+1 by ring,show 4-2*e-a-b=3-2*e-a-b+1 by ring,
    Gamma_add_one ht,Gamma_add_one ha,Gamma_add_one hr,Gamma_add_one hs]
  exact l _ _ _ _ _ _ _ _ _ _ _ hr hs

theorem move_line (a b e : ℝ) (ha : a ≠ 0) (hr : 1-e-a ≠ 0)
    (ht : 2-e-b ≠ 0) :
    ratio (a+1) (b-1) e =
      (2-e-b)*(b-1)/((1-e-a)*a)*ratio a b e := by
  by_cases hb : b-1 = 0
  · simp [hb,ratio,line]
  have l (r s t x y z i j k u v : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
      x*y*(t*z)/(u*i*j*k)/v =
        t*s/(r*u)*(x*(r*y)*z/(i*(s*j)*k)/v) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    rw [show t*s*(u⁻¹*r⁻¹)*(x*(r*y)*z*(k⁻¹*(j⁻¹*s⁻¹*i⁻¹))*v⁻¹) =
      (r*r⁻¹)*(s*s⁻¹)*(x*y*(t*z)*(k⁻¹*(j⁻¹*(i⁻¹*u⁻¹)))*v⁻¹) by ring]
    rw [mul_inv_cancel₀ hr,mul_inv_cancel₀ hs,one_mul,one_mul]
  unfold ratio line
  rw [show a+1+(b-1)=a+b by ring,show 2-e-(a+1)=1-e-a by ring,
    show 2-e-(b-1)=2-e-b+1 by ring,show 4-2*e-(a+1)-(b-1)=4-2*e-a-b by ring,
    show 2-e-a=1-e-a+1 by ring,
    Gamma_add_one ht,Gamma_add_one ha,Gamma_add_one hr,
    show Gamma b = (b-1)*Gamma (b-1) by simpa only [sub_add_cancel] using Gamma_add_one hb]
  exact l _ _ _ _ _ _ _ _ _ _ _ hr hb

end
end Theory.PlaneWave.Diagram
