import math.ConicalFields

/-!
# The two Maxwell equations and the scalar wave operator

For an electric two-form the conserved flux is the radial component
multiplied by the scalar coupling r³. A closed angular monopole is
source free with any radial coupling. These statements use covariant
divergence with the Levi-Civita connection.
-/
namespace Theory.ThermalSphere
set_option autoImplicit false
open Matrix Curvature
variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable {δ : Fin 4 → Derivation ℝ A A} {r f a b C D s c t Z : A}

def isRadial (δ : Fin 4 → Derivation ℝ A A) (x : A) := ∀ i, i ≠ 1 → δ i x = 0

def constant (δ : Fin 4 → Derivation ℝ A A) (x : A) := ∀ i, δ i x = 0

def gradient (δ : Fin 4 → Derivation ℝ A A) (r u : A) (i : Fin 4) := u * δ i r

namespace Chart

theorem log_gradient (h : Chart δ r f a b C s c t Z) :
    gradient δ r (2*b) = ![0,2*b,0,0] := by
  ext i
  fin_cases i <;> simp [gradient,h.dr]

theorem wave (h : Chart δ r f a b C s c t Z) (hd : C*D = 1) :
    Maxwell.covDiv δ (leviCivita δ (metric r f C s) (inverse (2*b) f D t))
        (inverse (2*b) f D t) (gradient δ r (2*b)) =
      (2*b)^2 * (2*(a-b*f)) := by
  rw [h.connection hd,h.log_gradient]
  have hs := h.angular
  simp [Maxwell.covDiv,Maxwell.nablaCo,Fin.sum_univ_four,inverse,gamma,
    Derivation.leibniz,Schwarzschild.deriv_two,h.db]
  grind

theorem current (h : Chart δ r f a b C s c t Z) (hd : C*D = 1)
    {X Y : A} (hx : isRadial δ X) (hy : isRadial δ Y) :
    Maxwell.current δ (leviCivita δ (metric r f C s) (inverse (2*b) f D t))
        (inverse (2*b) f D t) (field X (Y*s)) =
      ![-f*(2*b)*δ 1 X,2*b*δ 1 X,0,0] := by
  rw [h.connection hd]
  have hs := h.angular
  ext i
  fin_cases i <;> simp [Maxwell.current,divergence,nablaLow,dMat_apply,Matrix.mul_apply,
    Fin.sum_univ_four,inverse,gamma,field,Derivation.leibniz,h.ds,
    hx 0 (by decide),hx 2 (by decide),hx 3 (by decide),
    hy 0 (by decide),hy 2 (by decide),hy 3 (by decide)] <;> grind

theorem electric_iff (h : Chart δ r f a b C s c t Z) (hd : C*D = 1)
    {X : A} (hx : isRadial δ X) :
    Maxwell.current δ (leviCivita δ (metric r f C s) (inverse (2*b) f D t))
        (inverse (2*b) f D t) (r^3 • field X 0) = 0 ↔ constant δ (r^3*X) := by
  have he : r^3 • field X 0 = field (r^3*X) (0*s) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [field]
  have e : isRadial δ (r^3*X) := by
    intro i hi
    simp [Derivation.leibniz,Derivation.leibniz_pow,h.dr,hi,hx i hi]
  rw [he,h.current hd (Y := 0) e (by intro i _; exact map_zero _)]
  constructor
  · intro z i
    by_cases hi : i = 1
    · subst i
      have v : 2*b*δ 1 (r^3*X) = 0 := congrFun z 1
      rw [← one_mul (δ 1 _),← h.radial,mul_assoc,v,mul_zero]
    · exact e i hi
  intro z
  ext i
  fin_cases i <;> simp [z 1]

theorem magnetic (h : Chart δ r f a b C s c t Z) (hd : C*D = 1)
    {P : A} (hp : constant δ P) :
    Maxwell.current δ (leviCivita δ (metric r f C s) (inverse (2*b) f D t))
        (inverse (2*b) f D t) (r • field 0 (P*s)) = 0 := by
  have hm : r • field 0 (P*s) = field 0 (r*P*s) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [field,mul_assoc]
  have e : isRadial δ (r*P) := by
    intro i hi
    simp [Derivation.leibniz,h.dr,hi,hp i]
  rw [hm,h.current hd (X := 0) (by intro i _; exact map_zero _) e]
  ext i
  fin_cases i <;> simp

end Chart
end Theory.ThermalSphere
