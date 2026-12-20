import math.ConicalEquations

/-!
# A first integral of the coupled equations

Within the spherical chart the electric flux and one mass parameter
are constant. The radial metric is consequently fixed up to these two
constants. No black-hole metric function is assumed in this direction.
-/
namespace Theory.ThermalSphere
set_option autoImplicit false
open Matrix Curvature
variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable {δ : Fin 4 → Derivation ℝ A A} {r f a b C D s c t Z X P : A}

/-- The factor of four lets us express the mass without division in A. -/
def massParameter (r u D f e : A) := D*r^2 + (e*u)^2 - 4*f

theorem Chart.mass (h : Chart δ r f a b C s c t Z) (hd : C*D = 1)
    (he : constant δ (r^3*X)) (v : 4*((2*b)*(a-b*f)) = D-r^2*X^2) :
    constant δ (massParameter r (2*b) D f (r^3*X)) := by
  have hu := h.radial
  have d (i) : δ i D = 0 := by rw [Schwarzschild.deriv_inv _ hd,h.scale,mul_zero,neg_zero]
  have four (i) : δ i 4 = 0 := by
    rw [← map_ofNat (algebraMap ℝ A) 4,Derivation.map_algebraMap]
  generalize hz : r^3*X = e at he ⊢
  have w : 4*(a-b*f) = r*D-e^2*(2*b)^3 := by grind
  intro i
  simp only [massParameter,map_sub,map_add,Derivation.leibniz_pow,Derivation.leibniz,
    smul_eq_mul,h.dr,h.df,h.db,he i,d,four,Schwarzschild.deriv_two]
  split_ifs <;> simp
  linear_combination -2*w

theorem Chart.charges (h : Chart δ r f a b C s c t Z) (hd : C*D = 1)
    (hx : isRadial δ X)
    (sol : Equations δ (metric r f C s) (inverse (2*b) f D t) r (2*b)
      (field X 0) (field 0 (P*s))) :
    P^2 = 3*C ∧ constant δ (r^3*X) ∧
      constant δ (massParameter r (2*b) D f (r^3*X)) := by
  obtain ⟨_,hp,v⟩ := (h.balance_iff hd X P).mp ⟨sol.einstein,sol.scalar⟩
  have he := (h.electric_iff hd hx).mp sol.electric
  exact ⟨hp,he,h.mass hd he v⟩

theorem Chart.potentials (h : Chart δ r f a b C s c t Z)
    {e : A} (he : constant δ e) (hp : constant δ P) :
    Maxwell.fieldStrength δ ![-e*(2*b)^2,0,0,0] = field (-(2*e*(2*b)^3)) 0 ∧
    Maxwell.fieldStrength δ ![0,0,0,-P*c] = field 0 (P*s) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [field,Derivation.leibniz_pow,Derivation.leibniz,Schwarzschild.deriv_two,
      he 0,he 1,he 2,he 3,hp 0,hp 1,hp 2,hp 3,h.dc,h.db] <;> ring

theorem Chart.solution (h : Chart δ r f a b C s c t Z) (hd : C*D = 1)
    (hc : Commuting δ) {e : A} (he : constant δ e) (hp : constant δ P)
    (mag : P^2 = 3*C)
    (curvature : 4*Z = 4*e^2*(2*b)^4 + 3*D)
    (force : 4*((2*b)*(a-b*f)) = D - 4*e^2*(2*b)^4) :
    Equations δ (metric r f C s) (inverse (2*b) f D t) r (2*b)
      (field (-(2*e*(2*b)^3)) 0) (field 0 (P*s)) := by
  let X := -(2*e*(2*b)^3)
  have hu := h.radial
  have hx : isRadial δ X := by
    intro i hi
    simp [X,Derivation.leibniz_pow,Derivation.leibniz,he i,h.db,hi,Schwarzschild.deriv_two]
  have ex : r^3*X = -(2*e) := by
    calc
      _ = -(2*e)*(r*(2*b))^3 := by unfold X; ring
      _ = _ := by rw [hu,one_pow,mul_one]
  have xx : r^2*X^2 = 4*e^2*(2*b)^4 := by
    calc
      _ = 4*e^2*(2*b)^4*(r*(2*b))^2 := by unfold X; ring
      _ = _ := by rw [hu,one_pow,mul_one]
  have dp : (D*P)^2 = 3*D := by
    linear_combination D^2 * mag + 3*D * hd
  have bal := (h.balance_iff hd X P).mpr
    ⟨by rw [xx,dp]; exact curvature,mag,by rw [xx]; exact force⟩
  obtain ⟨ef,mf⟩ := h.potentials he hp
  refine ⟨hc,symmetric _ _ _ _,invertible f hu hd h.angular,hu,⟨_,ef.symm⟩,⟨_,mf.symm⟩,
    (h.electric_iff hd hx).mpr ?_,h.magnetic hd hp,bal.2,bal.1⟩
  rw [ex]
  intro i
  simp [Derivation.leibniz,he i,Schwarzschild.deriv_two]

end Theory.ThermalSphere
