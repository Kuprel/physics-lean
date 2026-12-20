import math.EventSectional
import math.EventSphericalSite

/-!
# Orbit and frame in the general spherical chart

Evaluate the connection and curvature of a compatible chart at
the equator. In the moving orthonormal basis the connection is
a rotation of the radial and tangential axes.
-/

namespace Theory.EventGeometry.Spherical.Site
noncomputable section
open Real Matrix Curvature Orbital

variable (S : Site)

def lapse := √S.f
def g := metric S.r S.f S.f⁻¹ 1
def coefficients := connection S.r S.r⁻¹ S.f S.f⁻¹ 1 0 1 (S.r*S.a)
def sec := sectional S.r⁻¹ S.f (S.r*S.a) S.l

def rm (i j a b : Fin 4) :=
  S.sec i j * ((if a = i then S.g j b else 0) - if a = j then S.g i b else 0)

section
variable {A : Type*} [CommRing A] [Algebra ℝ A] {δ : Fin 4 → Derivation ℝ A A}
  {r u f fi s co cs k l : A}

theorem at_equator (h : Chart δ r u f fi s co cs k l) (v : A →ₐ[ℝ] ℝ)
    (hr : v r = S.r) (hf : v f = S.f) (hs : v s = 1) (hc : v co = 0)
    (hk : v k = S.r*S.a) (hl : v l = S.l) :
    let Γ := leviCivita δ (metric r f fi s) (inverse u f fi cs)
    (∀ i a b, v (Γ i a b) = S.coefficients i a b) ∧
      (∀ i j a b, v (curvature δ Γ i j a b) = S.rm i j a b) := by
  have qu := congrArg v h.radius_unit
  have qs := congrArg v h.sine_unit
  have qf := congrArg v h.unit
  rw [map_mul,hr,map_one] at qu
  rw [map_mul,hs,one_mul,map_one] at qs
  rw [map_mul,hf,map_one] at qf
  have hu : v u = S.r⁻¹ := (inv_eq_of_mul_eq_one_right qu).symm
  have hi : v fi = S.f⁻¹ := (inv_eq_of_mul_eq_one_right qf).symm
  have m (i j : Fin 4) : v (metric r f fi s i j) = S.g i j := by
    fin_cases i <;> fin_cases j <;> simp [g,metric,hr,hf,hi,hs]
  have n (i j : Fin 4) : v (sectional u f k l i j) = S.sec i j := by
    fin_cases i <;> fin_cases j <;> simp [sec,sectional,hu,hf,hk,hl]
  constructor
  · intro i a b
    rw [h.levi]
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [coefficients,connection,hr,hf,hs,hc,hk,hu,hi,qs]
  · intro i j a b
    rw [h.components,map_mul,n,map_sub,rm]
    simp only [apply_ite v,m,map_zero]
end

theorem root_pos : 0 < S.lapse := sqrt_pos.mpr S.lapse_pos
theorem root_sq : S.lapse^2 = S.f := sq_sqrt S.lapse_pos.le

def staticFrame (p : V) : V := ![p 0/S.lapse,S.lapse*p 1,p 2/S.r,p 3/S.r]
def localFrame (p : V) := S.staticFrame (S.rider.boost p)
def velocityVector := S.localFrame ![1,0,0,0]

def along (p : V) : V := fun a =>
  ∑ i, S.velocityVector i * ∑ j, S.coefficients i a j * p j

theorem along_static (p : V) : S.along (S.staticFrame p) =
    S.staticFrame ![S.spin*S.rider.w*p 1,
      S.spin*S.rider.w*p 0-S.spin*S.rider.g*p 3,0,S.spin*S.rider.g*p 1] := by
  have e := S.hr
  have n := S.root_pos
  have z : S.r*S.a*S.rider.g/S.lapse = S.spin*S.rider.w := S.boost_rate
  have v : S.lapse*S.rider.w/S.r = S.spin*S.rider.g := S.rate
  rw [← z,← v]
  funext i
  fin_cases i <;>
    simp [along,velocityVector,localFrame,coefficients,connection,Observer.boost,
      staticFrame,Fin.sum_univ_four,← S.root_sq] <;> field_simp
  ring

theorem along_local (p : V) : S.along (S.localFrame p) =
    S.localFrame ![0,-S.spin*p 3,0,S.spin*p 1] := by
  rw [localFrame,localFrame,along_static]
  congr 1
  funext i
  fin_cases i <;> simp [Observer.boost]
  · ring
  · linear_combination -S.spin * p 3 * S.rider.norm
  · ring

theorem geodesic : S.along S.velocityVector = 0 := by
  rw [velocityVector,S.along_local]
  funext i
  fin_cases i <;> simp [localFrame,staticFrame,Observer.boost]

end
end Theory.EventGeometry.Spherical.Site
