import math.GaussianCompactness
import math.Schwarzschild

/-!
# Trapped spheres in an ingoing Gaussian mass model

At a fixed advanced time use the spherical ingoing metric with mass
aspect G E F(r/s)/c⁴. F is the enclosed fraction of the spatial Gaussian.
The model deposits the expectation of the massless packet energy in
this profile. No assertion about a full collapse evolution is needed.
-/
namespace Theory.GaussianCollapse
open GaussianRadii Schwarzschild Real
noncomputable section

def aspect (G c s E r : ℝ) := G * E * enclosed (r/s) / c^4
def expansion (r : ℝ) (X : Fin 4 → ℝ) := 2 * X 1 / r

def Trapped (m r : ℝ) :=
  expansion r ingoingRay < 0 ∧ expansion r (outgoingRay m r) < 0

def HasTrap (G c s E : ℝ) :=
  ∃ r > 0, Trapped (aspect G c s E r) r

variable {G c h s E r : ℝ}

theorem sphere (hr : 0 < r) (m : ℝ) : Trapped m r ↔ r < 2*m := by
  have hi : expansion r ingoingRay < 0 := div_neg_of_neg_of_pos (by norm_num [ingoingRay]) hr
  rw [Trapped, and_iff_right hi, expansion,div_lt_iff₀ hr,zero_mul]
  change 2 * (lapse m r⁻¹ / 2) < 0 ↔ _
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), lapse, sub_neg,
    ← div_eq_mul_inv,one_lt_div hr]

theorem compactness (hG : 0 < G) (hc : 0 < c) (hs : 0 < s) (he : 0 < E) :
    HasTrap G c s E ↔ s * c^4 < 2*G*E * ratio peak := by
  constructor
  · rintro ⟨r,hr,htr⟩
    have h₁ := (sphere hr _).mp htr
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (maximum (div_pos hr hs)) (by positivity))
    unfold ratio
    unfold aspect at h₁
    field_simp at h₁ ⊢
    linarith
  · intro ht
    have hp := peak_spec.1
    have hr := mul_pos hs hp
    refine ⟨s*peak,hr,(sphere hr _).mpr ?_⟩
    rw [aspect,mul_div_cancel_left₀ _ hs.ne']
    unfold ratio at ht
    field_simp at ht ⊢
    linarith

def criticalSq (G h c : ℝ) :=
  16 * peak^2 * exp (-peak^2) / π * (G*h/c^3)

theorem threshold (hG : 0 < G) (hh : 0 < h) (hc : 0 < c) (hs : 0 < s) :
    HasTrap G c s (mean (h*c/s)) ↔ s^2 < criticalSq G h c := by
  rw [mean_eq,compactness hG hc hs (by positivity),value,criticalSq]
  have hπ := Real.sq_sqrt pi_pos.le
  rw [show 16 * peak^2 * exp (-peak^2) / π =
      16 * peak^2 * exp (-peak^2) / (√π)^2 by rw [hπ]]
  field_simp
  ring_nf

theorem marginal (hc : 0 < c) (hs : 0 < s)
    (he : s^2 = criticalSq G h c) :
    expansion (s*peak) (outgoingRay (aspect G c s (mean (h*c/s)) (s*peak)) (s*peak)) = 0 := by
  have hp := peak_spec.1
  have e := sub_eq_zero.mp peak_spec.2
  have ha : s*peak = 2 * aspect G c s (mean (h*c/s)) (s*peak) := by
    rw [aspect,mul_div_cancel_left₀ _ hs.ne',← e,shell,mean_eq]
    rw [criticalSq,show 16 * peak^2 * exp (-peak^2) / π =
      16 * peak^2 * exp (-peak^2) / (√π)^2 by rw [Real.sq_sqrt pi_pos.le]] at he
    field_simp at he ⊢
    linarith
  simp only [expansion,outgoingRay,Matrix.cons_val_one,Matrix.cons_val_zero,lapse,← ha,
    mul_inv_cancel₀ (mul_pos hs hp).ne', sub_self,zero_div,mul_zero]

theorem resolution_floor (hG : 0 < G) (hh : 0 < h) (hc : 0 < c) (hs : 0 < s)
    (safe : ¬HasTrap G c s (mean (h*c/s))) :
    variance * criticalSq G h c ≤ spread s ^ 2 := by
  rw [spread_eq hs,mul_pow,sq_sqrt positive.le,mul_comm (s^2)]
  exact mul_le_mul_of_nonneg_left
    (not_lt.mp (mt (threshold hG hh hc hs).mpr safe)) positive.le

end
end Theory.GaussianCollapse
