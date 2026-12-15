import FromAxioms.BTZ

/-!
# Global AdS₃ in the mass convention of BTZ

Pull back the flat form of signature (2,2) on the hyperboloid. Use
unwrapped time, normalized to proper time at the centre, and an angular
coordinate with period 2π. Comparing stationary quadratic forms fixes
the mass and angular momentum simultaneously, before any thermodynamic
comparison.
-/
namespace FromAxioms.AdSVacuumEnergy
open Real BTZ
noncomputable section

abbrev Ambient := Fin 4 → ℝ

def norm22 (X : Ambient) := -(X 0 ^ 2 + X 1 ^ 2) + (X 2 ^ 2 + X 3 ^ 2)

def radiusT (L r : ℝ) := √(L ^ 2 + r ^ 2)

def position (L t r φ : ℝ) : Ambient :=
  ![radiusT L r * cos (t/L), radiusT L r * sin (t/L), r * cos φ, r * sin φ]

variable {L G r : ℝ}

theorem on_quadric (L t r φ : ℝ) : norm22 (position L t r φ) = -L ^ 2 := by
  simp only [norm22, position, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, radiusT,
    Real.sq_sqrt (show 0 ≤ L ^ 2 + r ^ 2 by positivity)]
  ring

def tangent (L t r φ a b c : ℝ) : Ambient :=
  ![r*b/radiusT L r * cos (t/L) - radiusT L r * sin (t/L) * (a/L),
    r*b/radiusT L r * sin (t/L) + radiusT L r * cos (t/L) * (a/L),
    b * cos φ - r * sin φ * c, b * sin φ + r * cos φ * c]

theorem differential (hL : 0 < L) (t r φ a b c : ℝ) :
    HasDerivAt (fun s => position L (t + s*a) (r + s*b) (φ + s*c))
      (tangent L t r φ a b c) 0 := by
  have line (u v : ℝ) : HasDerivAt (fun s : ℝ => u + s * v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add u
  have ht := (line t a).div_const L
  have hp := line φ c
  have hr := line r b
  have hρ : HasDerivAt (fun s : ℝ => radiusT L (r + s*b)) (r*b/radiusT L r) 0 := by
    apply ((((hr.pow 2).const_add (L ^ 2)).sqrt (show L ^ 2 + (r + 0*b) ^ 2 ≠ 0 by positivity))).congr_deriv
    simp [radiusT]
    ring
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · apply (hρ.mul ht.cos).congr_deriv
    simp [tangent]
    ring
  · apply (hρ.mul ht.sin).congr_deriv
    simp [tangent]
    ring
  · apply (hr.mul hp.cos).congr_deriv
    simp [tangent]
    ring
  · apply (hr.mul hp.sin).congr_deriv
    simp [tangent]
    ring

theorem polar (u v θ : ℝ) :
    (u * cos θ - v * sin θ)^2 + (u * sin θ + v * cos θ)^2 = u^2 + v^2 := by
  linear_combination (u^2+v^2) * (Real.cos_sq_add_sin_sq θ)

theorem induced (hL : 0 < L) (t r φ a b c : ℝ) :
    norm22 (tangent L t r φ a b c) =
      -(1+r^2/L^2)*a^2 + b^2/(1+r^2/L^2) + r^2*c^2 := by
  have hρ : 0 < radiusT L r := by unfold radiusT; positivity
  have hs : radiusT L r ^ 2 = L^2 + r^2 := Real.sq_sqrt (by positivity)
  have e := polar (r*b/radiusT L r) (radiusT L r * (a/L)) (t/L)
  have f := polar b (r*c) φ
  simp only [norm22, tangent, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_right_comm (radiusT L r) (sin _), mul_right_comm (radiusT L r) (cos _),
    mul_right_comm r (sin φ), mul_right_comm r (cos φ), e, f, div_pow, mul_pow (radiusT L r), hs]
  field_simp
  ring

/-- Time and angle increments agree in the stationary and ingoing charts
at fixed areal radius. Two independent measurements suffice to recover
both integration constants. -/
theorem charges (hL : 0 < L) (hG : 0 < G) (t r φ M J : ℝ) :
    (∀ a c : ℝ, BTZ.normSq L G M J r ![a,0,c] = norm22 (tangent L t r φ a 0 c)) ↔
      M = -1 / (8 * G) ∧ J = 0 := by
  have f (a c : ℝ) : BTZ.normSq L G M J r ![a,0,c] =
      (8*G*M - r^2/L^2)*a^2 - 8*G*J*a*c + r^2*c^2 := by
    simp [BTZ.normSq, BTZ.metric, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  simp_rw [f, induced hL]
  constructor
  · intro h
    have h₀ := h 1 0
    have h₁ := h 1 1
    simp only [one_pow, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, add_zero, sub_zero,
      mul_one] at h₀ h₁
    constructor
    · rw [eq_div_iff (by positivity)]
      linarith
    · have : G * J = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hG.ne'
  · rintro ⟨rfl,rfl⟩ a c
    field_simp
    ring

theorem pullback (hL : 0 < L) (hG : 0 < G) (hr : 0 < r) (t φ a b c : ℝ) :
    BTZ.normSq L G (thermalAdS G) 0 r ![a + b / (1 + r^2/L^2), b/r, c] =
      norm22 (tangent L t r φ a b c) := by
  have h := stationary_form L G (thermalAdS G) 0 r a b c hr.ne'
    (by rw [thermal_lapse hG]; positivity)
  rw [induced hL]
  simpa [thermal_lapse hG] using h

theorem transition (hL : 0 < L) (hG : 0 < G) {M J T : ℝ} (hT : 0 ≤ T)
    {t r φ : ℝ} (matchMetric : ∀ a c : ℝ,
      BTZ.normSq L G M J r ![a,0,c] = norm22 (tangent L t r φ a 0 c)) :
    free L G T (equilibrium L T) = M ↔ T = critical L := by
  rw [((charges hL hG t r φ M J).1 matchMetric).1]
  exact (hawking_page hL hG hT).2.1

end
end FromAxioms.AdSVacuumEnergy
