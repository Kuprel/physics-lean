import math.EventSphericalSurvey

/-!
# Equatorial null geodesics in the unknown spherical profile

Use static coordinates on the open exterior only. Both the curve
and its velocity are differentiated with respect to an affine
parameter. The acceleration uses the same connection as the
tidal experiment. The angular coordinate is unwrapped.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Matrix Orbital

variable (G : Exterior)

def path (T r φ : ℝ → ℝ) (t : ℝ) : V := ![T t,r t,π/2,φ t]

def tangent (E L r v : ℝ) : V := ![E/G.F (r^2), v, 0, L/r^2]

def form (r : ℝ) (u : V) := (metric r (G.F (r^2)) (G.F (r^2))⁻¹ 1 *ᵥ u) ⬝ᵥ u

def acceleration (r : ℝ) (u : V) : V := fun a =>
  let Γ := connection r r⁻¹ (G.F (r^2)) (G.F (r^2))⁻¹ 1 0 1 (r*G.A (r^2))
  Neg.neg (∑ i, u i * ∑ j, Γ i a j * u j)

structure NullAt (E L : ℝ) (T r φ v : ℝ → ℝ) (t : ℝ) : Prop where
  outside : √G.h < r t
  velocity : HasDerivAt (path T r φ) (tangent G E L (r t) (v t)) t
  geodesic : HasDerivAt (fun s => tangent G E L (r s) (v s))
    (acceleration G (r t) (tangent G E L (r t) (v t))) t
  null : form G (r t) (tangent G E L (r t) (v t)) = 0

def potential (L r : ℝ) := L^2*(G.F (r^2)/r^2)

variable {G} {E L r v : ℝ}

theorem radial_pos (b : √G.h < r) : 0 < r := (sqrt_pos.mpr G.hh).trans b

theorem inside (b : √G.h < r) : G.h < r^2 := by
  have g := pow_lt_pow_left₀ b (sqrt_nonneg G.h) (by decide : 2 ≠ 0)
  rwa [sq_sqrt G.hh.le] at g

theorem lapse_pos (b : √G.h < r) : 0 < G.F (r^2) := by
  have a := inside b
  have u := (G.strict_support le_rfl a).2
  rw [G.horizon,Exterior.line,Exterior.Q] at u
  linarith only [u,mul_pos (sub_pos.mpr a) (G.rising _ a.le)]

theorem null_iff (b : √G.h < r) :
    form G r (tangent G E L r v) = 0 ↔ v^2 = E^2-potential G L r := by
  have p := radial_pos b
  have q := lapse_pos b
  simp [tangent,form,metric,Matrix.mulVec,dotProduct,Fin.sum_univ_four,potential]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem acceleration_eq (b : √G.h < r) (e : v^2 = E^2 - potential G L r) :
    acceleration G r (tangent G E L r v) =
      ![-(2*r*G.A (r^2)*E*v)/G.F (r^2)^2, L^2*G.Q (r^2)/r^3,
        0, -(2*L*v)/r^3] := by
  have p := radial_pos b
  have q := lapse_pos b
  have k : E^2 = v^2 + L^2*(G.F (r^2)/r^2) := by rw [e,potential,sub_add_cancel]
  funext i
  fin_cases i <;> simp [acceleration,connection,tangent,Fin.sum_univ_four,Exterior.Q] <;>
    field_simp <;> first | ring1 | (rw [k];field_simp;ring)

variable {T R φ V₁ : ℝ → ℝ} {t : ℝ}

theorem assemble (b : √G.h < R t) (dr : HasDerivAt R (V₁ t) t)
    (dv : HasDerivAt V₁ (L^2*G.Q ((R t)^2)/(R t)^3) t)
    (dt : HasDerivAt T (E/G.F ((R t)^2)) t)
    (dq : HasDerivAt φ (L/(R t)^2) t)
    (e : (V₁ t)^2 = E^2-potential G L (R t)) : NullAt G E L T R φ V₁ t := by
  have a := radial_pos b
  have p := lapse_pos b
  have f := (G.first _ (inside b).le).comp (h := fun u => (R u)^2) t (dr.pow 2)
  refine ⟨b,?_,?_,(null_iff b).mpr e⟩
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [path,tangent]
    all_goals first | exact dr | exact dt | exact dq | exact hasDerivAt_const _ _
  rw [acceleration_eq b e]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [tangent]
  · apply ((hasDerivAt_const t E).div f p.ne').congr_deriv
    simp only [Function.comp_apply]
    ring
  · exact dv
  · exact hasDerivAt_const _ _
  · apply ((hasDerivAt_const t L).div (dr.pow 2) (show R t ^ 2 ≠ 0 by positivity)).congr_deriv
    simp only [Pi.pow_apply]
    field_simp
    ring

end
end Theory.EventGeometry.Spherical.Optics
