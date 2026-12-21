import math.AbelPolar

/-!
# Rescale the spatial coordinate at fixed momentum

For each nonzero p the factor √(m²+p²)/t is strictly positive.
This covers zero mass without assigning a value to any divergent
one-dimensional integral at p = 0.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real

def stripRay (t m : ℝ) (z : ℝ × ℝ) := ray (radius t z.2) m z.1

variable {m t p : ℝ}

theorem momentum_pos (m : ℝ) (u : p ≠ 0) : 0 < radius m p :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero u))

theorem radius_scale (h : 0 < t) {v : ℝ} (k : 0 < v) (x : ℝ) :
    radius v (v/t*x) = v/t * radius t x := by
  apply (sq_eq_sq₀ (positive k _).le (mul_nonneg (div_pos k h).le (positive h x).le)).mp
  rw [radius_sq,mul_pow,mul_pow,radius_sq]
  field_simp

theorem stripRay_eq (h : 0 < t) (u : p ≠ 0) (m x : ℝ) :
    stripRay t m (p,x) =
      radius m p / t * plane (density t m) (p,radius m p / t * x) := by
  have k := momentum_pos m u
  change exp (-radius t x * radius m p) / radius t x =
    radius m p / t * density t m (radius p (radius m p / t * x))
  unfold density
  rw [← collapse,radius_scale h k,
    show -t * (radius m p / t * radius t x) = -radius t x * radius m p by field_simp]
  have l := positive h x
  field_simp

theorem stripRay_slice (h : 0 < t) (u : p ≠ 0)
    (i : Integrable (fun q => plane (density t m) (p,q))) :
    Integrable (fun x => stripRay t m (p,x)) ∧
      (∫ x, stripRay t m (p,x)) = ∫ q, plane (density t m) (p,q) := by
  have k := div_pos (momentum_pos m u) h
  simp_rw [stripRay_eq h u]
  refine ⟨(i.comp_mul_left' k.ne').const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_mul_left
    (fun q => plane (density t m) (p,q)),smul_eq_mul,abs_of_pos (inv_pos.mpr k),
    mul_inv_cancel_left₀ k.ne']

theorem stripRay_integral (h : 0 < t) (a : 0 ≤ m) :
    Integrable (fun x => ∫ p, stripRay t m (p,x)) ∧
    (∫ x, ∫ p, stripRay t m (p,x)) = 2 * π * (exp (-t*m)/t) := by
  obtain ⟨i,e⟩ := polar h a
  have b : Measurable (stripRay t m) := by unfold stripRay ray radius; fun_prop
  have v (z : ℝ × ℝ) : 0 ≤ stripRay t m z :=
    div_nonneg (exp_pos _).le (sqrt_nonneg _)
  have j : ∀ᵐ p ∂(volume : Measure ℝ), Integrable (fun x => stripRay t m (p,x)) ∧
      (∫ x, stripRay t m (p,x)) = ∫ q, plane (density t m) (p,q) := by
    filter_upwards [Measure.ae_ne _ 0,i.prod_right_ae] with p u d
    exact stripRay_slice h u d
  obtain ⟨u,w⟩ := swap b v i.integral_prod_left j
  exact ⟨u,w.trans ((integral_prod _ i).symm.trans e)⟩

end
end Theory.RadialTrace
