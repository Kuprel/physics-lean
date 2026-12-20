import math.AdSKleinGordon
import math.CylinderZonal

/-!
# A two-point equality from global AdS₅ radial integrals

Only one overall factor is fixed, by requiring unit weight for the
lowest mode. All higher radial and angular weights follow from the
Klein–Gordon integral. The sum is over all modes, with no energy cutoff.
-/
namespace Theory.AdSFive
noncomputable section
set_option autoImplicit false
open Cylinder AdSNormal

/-- Normalize the extrapolated field at its primary, once per dimension. -/
def strength (p n l : ℕ) : ℝ := kg p 0 0 / kg p n l

theorem primary_kg (p : ℕ) : kg p 0 0 = 1/((p:ℝ)+1) := by
  have h := kg_factor p 0 0
  have e : radialFactor p (0+1) 0 = p+1 := by simp [radialFactor]
  rw [e, Nat.cast_add, Nat.cast_one] at h
  exact (eq_div_iff (by positivity)).mpr h

theorem strength_pos (p n l : ℕ) : 0 < strength p n l :=
  div_pos (kg_pos _ _ _) (kg_pos _ _ _)

theorem strength_level (p n l : ℕ) :
    strength p n l * (l+1) = (level p n l:ℝ) / (p+1) := by
  rw [strength, primary_kg, ← match_level]
  ring

def coefficient (p : ℕ) (q : ℂ) (t : ℝ) (nl : ℕ × ℕ) :=
  (strength p nl.1 nl.2:ℂ) * (((nl.2:ℂ)+1) * zonal nl.2 t) *
    q ^ energy p nl.1 nl.2

def response (p : ℕ) (q : ℂ) (t : ℝ) := ∑' nl, coefficient p q t nl

theorem hasSum_response (p : ℕ) {q : ℂ} (hq : ‖q‖ < 1) {t : ℝ} (ht : |t| ≤ 1) :
    HasSum (coefficient p q t) (twoPoint (p+2) q t) := by
  refine (twoPoint_series p hq ht).congr_fun ?_
  rintro ⟨n,l⟩
  have e := congrArg Complex.ofReal (strength_level p n l)
  push_cast at e
  dsimp only [coefficient, energy]
  rw [← e]
  ring

theorem cylinder_equality (p : ℕ) {q : ℂ} (hq : ‖q‖ < 1) {t : ℝ} (ht : |t| ≤ 1) :
    response p q t = (q / (1-2*q*t+q^2))^(p+2) :=
  (hasSum_response p hq ht).tsum_eq

theorem coincident (p : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun nl : ℕ × ℕ => (strength p nl.1 nl.2:ℂ) * ((nl.2:ℂ)+1)^2 *
      q^energy p nl.1 nl.2) (q^(p+2) / (1-q)^(2*(p+2))) := by
  have e := hasSum_response p hq (show |(1:ℝ)| ≤ 1 by norm_num)
  rw [twoPoint, propagator, Complex.ofReal_one, mul_one,
    show 1-2*q+q^2 = (1-q)^2 by ring, div_pow, ← pow_mul] at e
  refine e.congr_fun ?_
  intro nl
  rw [coefficient, zonal_pole, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, sq]

end
end Theory.AdSFive
