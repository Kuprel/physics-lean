import math.EventRadialTides
import math.EventRadialPlanes

/-!
# Evaluation in a spherical chart at the observation point

The abstract connection and curvature evaluated on the equator
are exactly the quantities used for the transported clock.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Real Matrix Curvature Orbital Optics

namespace Frame
variable (B : Frame)
variable {A : Type*} [CommRing A] [Algebra ℝ A] {δ : Fin 4 → Derivation ℝ A A}
  {r u f fi d di s co cs k l e : A}

theorem at_equator (h : Jet δ r u f fi d di s co cs k l e)
    (z : ∀ i : Fin 4, i ≠ 1 → δ i e = 0) (v : A →ₐ[ℝ] ℝ)
    (hr : v r = B.S.r) (hf : v f = B.S.f/B.d) (hd : v d = B.d) (he : v e = B.e)
    (hs : v s = 1) (hc : v co = 0)
    (hk : v k = B.S.r*B.S.a/B.d) (hl : v l = B.S.l/B.d) :
    let Γ := leviCivita δ (metric r f (fi*di) s) (inverse u (f*d) fi cs)
    (∀ i a b, v (Γ i a b) = B.coefficients i a b) ∧
      (∀ i j a b, v (curvature δ Γ i j a b) = B.rm i j a b) := by
  have hu : v u = B.S.r⁻¹ := by
    have g := congrArg v h.radius_unit
    rw [map_mul,hr,map_one] at g
    exact (inv_eq_of_mul_eq_one_right g).symm
  have hi : v di = B.d⁻¹ := by
    have g := congrArg v h.inverse_radial
    rw [map_mul,hd,map_one] at g
    exact (inv_eq_of_mul_eq_one_right g).symm
  have hcs : v cs = 1 := by
    have g := congrArg v h.sine_unit
    rwa [map_mul,hs,one_mul,map_one] at g
  have hy : v fi = B.d*B.S.f⁻¹ := by
    have g := congrArg v h.unit
    rw [map_mul,hf,map_one] at g
    rw [← inv_eq_of_mul_eq_one_right g,inv_div,div_eq_mul_inv]
  have o : v fi * v di = B.S.f⁻¹ := by rw [hy,hi,mul_right_comm,mul_inv_cancel₀ B.pos.ne',one_mul]
  have m (i j : Fin 4) : v (metric r f (fi*di) s i j) = B.g i j := by
    fin_cases i <;> fin_cases j <;> simp [metric,g,hr,hf,hs,o]
  have n (i j : Fin 4) : v (planes u f d k l e i j) = B.sec i j := by
    fin_cases i <;> fin_cases j <;> simp [planes,sec,hu,hf,hd,hk,hl,he]
  constructor
  · intro i a b
    rw [h.levi]
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [coefficients,gamma,hr,hu,hf,hy,hd,hi,hs,hc,hcs,hk,he]
  · intro i j a b
    rw [h.components z,map_mul,n,map_sub,rm]
    simp only [apply_ite v,m,map_zero]

end Frame

namespace Factor
variable {G : Exterior} (U : Factor G) (F : Flash G) (h : U.small F)

def frame : Frame := ⟨U.site F h,U.D F.o,U.E F.o,U.at_receiver F⟩

theorem parameters :
    let S := (U.frame F h).S
    let d := (U.frame F h).d
    S.f/d = G.F F.x ∧ S.r*S.a/d = F.o*G.A F.x ∧
      S.l/d = G.A F.x+2*F.x*G.J F.x := by
  have z := U.at_receiver F
  have u := U.radius F h
  change (U.site F h).f / U.D F.o = _ ∧
    (U.site F h).r * (U.site F h).a / U.D F.o = _ ∧ (U.site F h).l / U.D F.o = _
  rw [u]
  simp only [site,scale,Flash.orbit,Exterior.site]
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem motion :
    (U.frame F h).velocity = ![F.clock⁻¹,0,0,F.ω/F.clock] := by
  have m := U.root_pos (F.inner.trans F.span)
  have n := F.clock_pos
  change (U.frame F h).cast (U.site F h).velocityVector = _
  rw [Site.motion,U.redshift]
  change (U.frame F h).cast ![_,0,0,(U.site F h).spin / _] = _
  rw [U.spin]
  funext i
  fin_cases i <;> simp [Frame.cast,frame,show √(U.D F.o) = U.root F.o from rfl]
  all_goals field_simp

end Factor
end
end Theory.EventGeometry.Spherical.Radial
