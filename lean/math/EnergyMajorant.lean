import math.EnergyPower

/-!
# An integrable bound for time differences

Use the conserved radial estimates at the start of a time
interval. After taking six powers of spatial distance, the
remaining bound is a constant times a Cauchy kernel.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}

theorem cauchy_finite (p : 0 < t) (C : ℝ) :
    Integrable (fun r : ℝ => C/(t^2+r^2)) := by
  refine ((integrable_inv_one_add_sq.comp_div p.ne').const_mul (C/t^2)).congr
    (ae_of_all _ fun r => ?_)
  have h : 0 < t^2+r^2 := by positivity
  field_simp

theorem even_bound (p : 0 < t) (v : t ≤ u) (r : ℝ) {k : ℕ} (e : Even k)
    {z B : ℝ} (b : 0 ≤ z) (c : radius u r ^ (k+2)*z ≤ B) :
    r^k*z ≤ B/(t^2+r^2) := by
  have a := p.trans_le v
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ c
  rw [pow_add,mul_right_comm (r^k),← e.pow_abs]
  refine mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (abs_nonneg _) (space_le a r) k) ?_ (by positivity)
    (pow_nonneg (radius_pos a _).le _)) b
  rw [radius_sq]
  exact add_le_add_left (pow_le_pow_left₀ p.le v 2) _

theorem slope_bound (A : Data) (p : 0 < t) (v : t ≤ u) (r : ℝ) :
    r^6 * slopeAt A u r ≤ t^7*A.X t/(t^2+r^2) :=
  even_bound p v r (by norm_num : Even 6) (slope_nonneg A (p.trans_le v) r)
    (radial_X A p v r)

theorem fourth_bound (d : Sixth A) (p : 0 < t) (r : ℝ) :
    r^4*A.field t r ≤ t^6*A.Y t/(t^2+r^2) :=
  even_bound p le_rfl r (by norm_num : Even 4) (field_pos A p r).le (radial_Y d p le_rfl r)

theorem quotient (A : Data) (p : 0 < t) (r : ℝ) {h : ℝ} (e : 0 < h) :
    ∃ v ∈ Ioo t (t+h), (A.field t r-A.field (t+h) r)/h = v*slopeAt A v r := by
  obtain ⟨v,w,b⟩ := exists_hasDerivAt_eq_slope (fun x => A.field x r)
    (fun x => -x*slopeAt A x r) (show t < t+h by linarith)
    (fun x a => (clock_derivative A (p.trans_le a.1) r).continuousAt.continuousWithinAt)
    (fun x a => clock_derivative A (p.trans a.1) r)
  refine ⟨v,w,?_⟩
  rw [add_sub_cancel_left,neg_mul] at b
  rw [← neg_sub (A.field (t+h) r),neg_div,← b,neg_neg]

end
end Theory.RadialEnergy
