import math.OrbitRadial

/-!
# Circular timelike orbits

A model consists of a positive mass parameter and a radius outside
the circular null orbit. The angular momentum is fixed in magnitude
by stationarity of the radial potential. Choose its positive sign.
Geometric units are used throughout.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Real

structure Circle where
  m : ℝ
  r : ℝ
  hm : 0 < m
  outside : 3*m < r

namespace Circle
variable (C : Circle)

def u := C.m / C.r
def z := 1 - 3*C.u
def f := Orbit.lapse C.m C.r
def lapse := √C.f
def w := √(C.m / (C.r - 3*C.m))
def gamma := √(1 + C.w^2)
def momentum := C.r * C.w
def omega := C.w / C.r
def rate := C.gamma / C.lapse

theorem hr : 0 < C.r := by linarith [C.hm,C.outside]
theorem hu : 0 < C.u := div_pos C.hm C.hr
theorem hz : 0 < C.z := by
  rw [z,u,← mul_div_assoc,sub_pos,div_lt_iff₀ C.hr,one_mul]
  exact C.outside

theorem z_lt : C.z < 1 := by unfold z; linarith [C.hu]

theorem f_eq : C.f = 1 - 2*C.u := by rw [f,Orbit.lapse,u,mul_div_assoc]
theorem hf : 0 < C.f := by rw [f_eq]; have h := C.hz; unfold z at h; linarith [C.hu]
theorem lapse_pos : 0 < C.lapse := sqrt_pos.mpr C.hf
theorem lapse_sq : C.lapse^2 = C.f := sq_sqrt C.hf.le
theorem w_pos : 0 < C.w := sqrt_pos.mpr (div_pos C.hm (sub_pos.mpr C.outside))
theorem w_sq : C.w^2 = C.m / (C.r-3*C.m) :=
  sq_sqrt (div_pos C.hm (sub_pos.mpr C.outside)).le

theorem w_rule : C.w^2 * C.z = C.u := by
  have h := C.hr
  have k := sub_pos.mpr C.outside
  have ez : C.z = (C.r-3*C.m)/C.r := by
    rw [z,u,sub_div,div_self h.ne',mul_div_assoc]
  rw [w_sq,ez,div_mul_div_cancel₀ k.ne',u]

theorem gamma_pos : 0 < C.gamma := sqrt_pos.mpr (by positivity)
theorem gamma_sq : C.gamma^2 = 1 + C.w^2 := sq_sqrt (by positivity)
theorem gamma_rule : C.gamma^2 * C.z = C.f := by
  rw [gamma_sq,add_mul,w_rule,f_eq,z]
  ring

theorem rate_pos : 0 < C.rate := div_pos C.gamma_pos C.lapse_pos
theorem rate_sq : C.rate^2 * C.z = 1 := by
  rw [rate,div_pow,lapse_sq,div_mul_eq_mul_div,gamma_rule,div_self C.hf.ne']

theorem velocity : C.u * C.gamma^2 = C.f * C.w^2 := by
  rw [← C.gamma_rule,← C.w_rule]
  ring

theorem momentum_sq : C.momentum^2 = C.m * C.r^2 / (C.r-3*C.m) := by
  rw [momentum,mul_pow,w_sq]
  ring

theorem circular : Orbit.slope C.m 1 C.momentum C.r = 0 := by
  rw [Orbit.slope,C.momentum_sq,div_mul_cancel₀ _ (sub_pos.mpr C.outside).ne']
  ring

theorem stable_iff : 0 ≤ Orbit.second C.m 1 C.momentum C.r ↔ 1/2 ≤ C.z := by
  rw [(Orbit.stability C.hm C.hr C.circular).1,z,u,← mul_div_assoc]
  have h := C.hr
  constructor <;> intro k
  · field_simp
    linarith
  · field_simp at k
    linarith

theorem geodesic (t : ℝ) : Orbit.Geodesic C.m 1 (fun _ => C.r) (fun _ => C.rate)
    (fun _ => 0) (fun _ => C.omega) t := by
  have hr := C.hr
  have hn := C.lapse_pos
  have bal := C.velocity
  rw [u,← C.lapse_sq] at bal
  have accel : -C.m/C.r^2 * C.rate^2 + C.r*C.omega^2 = 0 := by
    unfold rate omega
    field_simp at bal ⊢
    linarith
  have norm : C.f*C.rate^2 - C.r^2*C.omega^2 = 1 := by
    rw [rate,omega,div_pow,div_pow,lapse_sq,gamma_sq]
    have hf := C.hf
    field_simp
    ring
  refine ⟨hr,hasDerivAt_const _ _,?_,?_,?_,?_⟩
  · rw [accel]; exact hasDerivAt_const _ _
  · apply (hasDerivAt_const t (0 : ℝ)).congr_deriv
    change 0 = -C.m/C.r^2 * (C.f*C.rate^2 - 2*C.rate*0) + C.f*C.r*C.omega^2
    linear_combination -C.f * accel
  · simp only [mul_zero,zero_mul,zero_div]
    exact hasDerivAt_const _ _
  · simp only [mul_zero,sub_zero]
    exact norm

end Circle
end
end Theory.EventGeometry.Orbital
