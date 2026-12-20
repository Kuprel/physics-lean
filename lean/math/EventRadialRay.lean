import math.EventRadialSite
import math.EventRadialJet

/-!
# Null geodesics in the metric with independent radial coefficient

Use the same connection as the clock. The radial velocity is
multiplied by √d. Its change in the affine parameter contains
an additional term involving the derivative of d.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Matrix Orbital Optics

variable {G : Exterior} (U : Factor G)

def form (r : ℝ) (p : V) :=
  (metric r (G.F (r^2)) ((G.F (r^2))⁻¹*(U.D r)⁻¹) 1 *ᵥ p) ⬝ᵥ p

def acceleration (r : ℝ) (p : V) : V := fun a =>
  let Γ := gamma r r⁻¹ (G.F (r^2)) (G.F (r^2))⁻¹ (U.D r) (U.D r)⁻¹
    1 0 1 (r*G.A (r^2)) (U.E r)
  Neg.neg (∑ i, p i * ∑ j, Γ i a j * p j)

structure NullAt (E L : ℝ) (T R φ v : ℝ → ℝ) (t : ℝ) : Prop where
  outside : √G.h < R t
  velocity : HasDerivAt (path T R φ) (tangent G E L (R t) (v t)) t
  geodesic : HasDerivAt (fun s => tangent G E L (R s) (v s))
    (U.acceleration (R t) (tangent G E L (R t) (v t))) t
  null : U.form (R t) (tangent G E L (R t) (v t)) = 0

variable {r v E L : ℝ}

theorem null_iff (b : √G.h < r) :
    U.form r (tangent G E L r v) = 0 ↔ v^2 = U.D r*(E^2-potential G L r) := by
  have p := radial_pos b
  have q := lapse_pos b
  have h := U.pos r b
  simp [tangent,form,metric,Matrix.mulVec,dotProduct,Fin.sum_univ_four,potential]
  field_simp
  constructor <;> intro m <;> linarith only [m]

def radialRate (E L r : ℝ) :=
  U.D r * (L^2*G.Q (r^2)/r^3) + U.E r * (E^2-potential G L r)

theorem acceleration_eq (b : √G.h < r) (e : v^2 = U.D r*(E^2-potential G L r)) :
    U.acceleration r (tangent G E L r v) =
      ![-(2*r*G.A (r^2)*E*v)/G.F (r^2)^2,U.radialRate E L r,0,-(2*L*v)/r^3] := by
  have p := radial_pos b
  have q := lapse_pos b
  have h := U.pos r b
  funext i
  fin_cases i <;> simp [acceleration,gamma,tangent,Fin.sum_univ_four,Exterior.Q,
    radialRate,potential]
  all_goals ring_nf
  all_goals rw [e]
  all_goals unfold potential
  all_goals field_simp
  all_goals ring

variable {T R φ V₁ : ℝ → ℝ} {t : ℝ}

theorem assemble (b : √G.h < R t) (dr : HasDerivAt R (V₁ t) t)
    (dv : HasDerivAt V₁ (U.radialRate E L (R t)) t)
    (dt : HasDerivAt T (E/G.F ((R t)^2)) t)
    (dq : HasDerivAt φ (L/(R t)^2) t)
    (e : (V₁ t)^2 = U.D (R t)*(E^2-potential G L (R t))) : U.NullAt E L T R φ V₁ t := by
  have a := radial_pos b
  have p := lapse_pos b
  have f := (G.first _ (inside b).le).comp (h := fun u => (R u)^2) t (dr.pow 2)
  refine ⟨b,?_,?_,(U.null_iff b).mpr e⟩
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [path,tangent]
    all_goals first | exact dr | exact dt | exact dq | exact hasDerivAt_const _ _
  rw [U.acceleration_eq b e]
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
end Theory.EventGeometry.Spherical.Radial.Factor
