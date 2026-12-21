import math.WilsonCrossing

/-!
# Uniform tails for the radial energy and its derivative

At positive time the radial distance is at least the time, and
also at least the magnitude of the spatial offset. The sixth power
bound for the energy and the seventh power bound for its derivative
give integrable spatial estimates.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}

def Sixth (A : Data) := ∀ s t, 0 < s → s ≤ t → A.Y t ≤ (s/t)^6*A.Y s

def slopeAt (A : Data) (t r : ℝ) := A.X (radius t r) / radius t r

theorem time_le (p : 0 < t) (r : ℝ) : t ≤ radius t r :=
  (sq_le_sq₀ p.le (radius_pos p r).le).mp (by rw [radius_sq]; linarith [sq_nonneg r])

theorem space_le (p : 0 < t) (r : ℝ) : |r| ≤ radius t r :=
  (sq_le_sq₀ (abs_nonneg _) (radius_pos p r).le).mp
    (by rw [sq_abs,radius_sq]; linarith [sq_nonneg t])

theorem slope_nonneg (A : Data) (p : 0 < t) (r : ℝ) : 0 ≤ slopeAt A t r :=
  div_nonneg (A.down _ (radius_pos p r)) (radius_pos p r).le

theorem field_pos (A : Data) (p : 0 < t) (r : ℝ) : 0 < A.field t r :=
  A.pos _ (radius_pos p r)

theorem radial_Y (d : Sixth A) (p : 0 < t) (b : t ≤ u) (r : ℝ) :
    radius u r ^ 6 * A.field u r ≤ t^6*A.Y t := by
  have v := p.trans_le b
  have h := d _ _ p (b.trans (time_le v r))
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos (radius_pos v r) _),mul_comm] at h
  exact h

theorem radial_X (A : Data) (p : 0 < t) (b : t ≤ u) (r : ℝ) :
    radius u r ^ 8 * slopeAt A u r ≤ t^7*A.X t := by
  have v := p.trans_le b
  have k := radius_pos v r
  rw [slopeAt,show radius u r ^ 8 = radius u r ^ 7 * radius u r by ring,
    mul_assoc,mul_div_cancel₀ _ k.ne']
  exact A.weighted_bound p (b.trans (time_le v r))

theorem y_bound (d : Sixth A) (p : 0 < t) (r : ℝ) :
    r^6*A.field t r ≤ t^6*A.Y t := by
  refine le_trans ?_ (radial_Y d p le_rfl r)
  refine mul_le_mul_of_nonneg_right ?_ (field_pos A p r).le
  simpa only [Even.pow_abs (by norm_num : Even 6)] using
    pow_le_pow_left₀ (abs_nonneg r) (space_le p r) 6

theorem x_bound (A : Data) (p : 0 < t) (r : ℝ) :
    r^8*slopeAt A t r ≤ t^7*A.X t := by
  refine le_trans ?_ (radial_X A p le_rfl r)
  refine mul_le_mul_of_nonneg_right ?_ (slope_nonneg A p r)
  simpa only [Even.pow_abs (by norm_num : Even 8)] using
    pow_le_pow_left₀ (abs_nonneg r) (space_le p r) 8

theorem clock_derivative (A : Data) (p : 0 < t) (r : ℝ) :
    HasDerivAt (fun u => A.field u r) (-t*slopeAt A t r) t := by
  have c : HasDerivAt (fun u => radius u r) (t / radius t r) t := by
    have d := (((hasDerivAt_id' t).pow 2).add_const (r^2)).sqrt
      (show t^2+r^2 ≠ 0 by positivity)
    convert d using 1 <;> try rfl
    norm_num [radius]
    ring
  refine ((A.dy _ (radius_pos p r)).comp t c).congr_deriv ?_
  simp only [slopeAt]
  ring

end
end Theory.RadialEnergy
