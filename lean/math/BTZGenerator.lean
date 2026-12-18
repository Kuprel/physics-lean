import math.BTZRadii
import math.BTZCylinder

/-!
# The normal generator on the angular quotient
-/
namespace Theory.BTZQuotient
open Matrix Theory.AdSGlobal Real Set
open scoped Matrix.Norms.Operator Topology
noncomputable section

variable {L G M J p q r : ℝ}

theorem Radii.factor (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) (hr : 0 < r) :
    BTZ.lapse L G M J r = (r^2-p^2)*(r^2-q^2)/(L^2*r^2) := by
  obtain ⟨e,f⟩ := h.charges hL hG
  rw [← e,← f,BTZ.lapse_factors hL.ne' hG.ne' hr.ne']

theorem Radii.roots (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) (hr : 0 < r) :
    BTZ.lapse L G M J r = 0 ↔ r = p ∨ r = |q| := by
  have hp := (abs_nonneg _).trans h.order
  rw [h.factor hL hG hr,div_eq_zero_iff,or_iff_left (by positivity),mul_eq_zero,
    sub_eq_zero,sub_eq_zero,sq_eq_sq₀ hr.le hp,← sq_abs q,sq_eq_sq₀ hr.le (abs_nonneg _)]

theorem Radii.lapse_pos (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) (hr : p < r) :
    0 < BTZ.lapse L G M J r := by
  obtain ⟨e,f⟩ := h.charges hL hG
  rw [← e,← f]
  exact BTZ.exterior_lapse_pos hL.ne' hG.ne' h.order hr

def tensor (L G M J r : ℝ) := BTZ.metric (1/L^2) (8*G*M) (4*G*J) r

theorem nonsingular (L G M J : ℝ) (hr : 0 < r) :
    (tensor L G M J r).det ≠ 0 ∧
      tensor L G M J r * BTZ.inverse (1/L^2) (8*G*M) (4*G*J) r r⁻¹ = 1 := by
  unfold tensor
  rw [BTZ.metric_det]
  exact ⟨neg_ne_zero.mpr (by positivity),BTZ.metric_inverse _ _ _ _ _ (mul_inv_cancel₀ hr.ne')⟩

def generator (L p q : ℝ) : Fin 3 → ℝ := ![1,0,BTZ.angularVelocity L p q]

/-- The lowered generator is dr, since d(log r) = dr/r in this chart. -/
theorem Radii.normal (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) (hp : 0 < p) :
    tensor L G M J p *ᵥ generator L p q = ![0,p,0] := by
  obtain ⟨e,f⟩ := h.charges hL hG
  rw [← e,← f]
  funext i
  fin_cases i <;> simp [generator,tensor,BTZ.metric,BTZ.mass,BTZ.spin,BTZ.angularVelocity,
    Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> field_simp <;> ring

theorem Radii.tangent_norm (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) (hp : 0 < p)
    (u v : ℝ) : BTZ.normSq L G M J p ![u,0,v] =
      p^2*(v - u*BTZ.angularVelocity L p q)^2 := by
  obtain ⟨e,f⟩ := h.charges hL hG
  rw [← e,← f]
  simp [BTZ.normSq,BTZ.metric,BTZ.mass,BTZ.spin,BTZ.angularVelocity,
    Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  field_simp
  ring

/-- The unique unit-time null direction tangent to the horizon. -/
theorem Radii.velocity (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) (hp : 0 < p)
    (v : ℝ) : BTZ.normSq L G M J p ![1,0,v] = 0 ↔ v = q/(L*p) := by
  rw [h.tangent_norm hL hG hp,one_mul,mul_eq_zero,or_iff_right (by positivity),
    sq_eq_zero_iff,sub_eq_zero,BTZ.angularVelocity]

theorem Radii.acceleration (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) (hp : 0 < p) :
    BTZ.acceleration L G M J p (generator L p q) = BTZ.surfaceGravity L p q • generator L p q := by
  obtain ⟨e,f⟩ := h.charges hL hG
  rw [← e,← f]
  exact BTZ.generator_acceleration hL.ne' hG.ne' hp.ne' q

/-- Translation in ingoing time and rotation with constant velocity on
the cylinder with dimensionless time and radius. -/
def helix (L ω s : ℝ) (z : Cylinder) : Cylinder :=
  (z.1 * Circle.exp (s*ω),z.2.1+s/L,z.2.2)

theorem helix_group (L ω s t : ℝ) (z : Cylinder) :
    helix L ω (s+t) z = helix L ω s (helix L ω t z) := by
  simp only [helix,add_mul,Circle.exp_add,Prod.mk.injEq]
  exact ⟨by rw [mul_comm (Circle.exp (s*ω)),mul_assoc],by ring,trivial⟩

theorem helix_lift (L ω s : ℝ) (z : Coordinates) :
    helix L ω s (AngularCover.project z) =
      AngularCover.project (z.1+s*ω,z.2.1+s/L,z.2.2) := by
  simp [helix,AngularCover.project,Circle.exp_add]

/-- The lift is a pair of ambient isometries commuting with the deck action.
The horizons are invariant since this translation fixes the radius. -/
theorem helix_isometry (L ω s a b x t r : ℝ) :
    develop a b (t+s/L) r (x+s*ω) =
      step a (s/L+s*ω) * develop a b t r x * step b (s/L-s*ω) :=
  translate a b t r x (s/L) (s*ω)

theorem helix_tangent (ω t r x s : ℝ) :
    HasDerivAt (fun y : ℝ => ![t+y,log r,x+y*ω]) ![1,0,ω] s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact (hasDerivAt_id' s).const_add t
  · exact hasDerivAt_const s (log r)
  · simpa using ((hasDerivAt_id' s).mul_const ω).const_add x

end
end Theory.BTZQuotient
