import math.PlaneGaussian

/-!
# A vector-valued Gaussian mode

The squared norm of a polynomial in a free complex coordinate
may have arbitrary vector coefficients. Angle integration removes
the mixed terms, leaving the factorial weights.
-/
namespace Theory.Droplet.Cell
noncomputable section
set_option autoImplicit false
open MeasureTheory PlaneGaussian Finset Complex
open Real (pi)
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def polynomial (v : ℕ → H) (q : ℕ) (z : ℂ) :=
  ∑ r ∈ range (q+1), z^r • v r

def mass (p : ℂ → H) := (∫ z : ℂ, ‖p z‖^2 * gaussian z) / pi

theorem gram_expand (v : ℕ → H) (q : ℕ) (z : ℂ) :
    ((‖polynomial v q z‖^2 * gaussian z:ℝ):ℂ) =
      ∑ r ∈ range (q+1), ∑ s ∈ range (q+1), ⟪v r,v s⟫_ℂ * mixed r s z := by
  have h : (‖polynomial v q z‖:ℂ)^2 =
      ⟪polynomial v q z,polynomial v q z⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (polynomial v q z)).symm
  rw [ofReal_mul,ofReal_pow,h,polynomial,sum_inner,Finset.sum_mul]
  apply sum_congr rfl
  intro r _
  rw [inner_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro s _
  rw [inner_smul_left,inner_smul_right,map_pow,mixed]
  ring

theorem gram_integral (v : ℕ → H) (q : ℕ) :
    Integrable (fun z => ‖polynomial v q z‖^2 * gaussian z) ∧
    mass (polynomial v q) = ∑ r ∈ range (q+1), r.factorial * ‖v r‖^2 := by
  have h (r s : ℕ) : Integrable (fun z => ⟪v r,v s⟫_ℂ * mixed r s z) :=
    (mixed_integrable r s).const_mul _
  constructor
  · have e : Integrable (fun z => ((‖polynomial v q z‖^2 * gaussian z:ℝ):ℂ)) := by
      simp_rw [gram_expand]
      exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => h r s
    exact e.re
  apply ofReal_injective
  rw [mass,ofReal_div,← integral_complex_ofReal,div_eq_iff (ofReal_ne_zero.mpr Real.pi_ne_zero),
    ofReal_sum,Finset.sum_mul]
  simp_rw [gram_expand]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => h r s]
  apply sum_congr rfl
  intro r hr
  rw [integral_finsetSum _ (fun s _ => h r s),sum_eq_single_of_mem r hr]
  · rw [integral_const_mul,PlaneGaussian.diagonal]
    have e : ⟪v r,v r⟫_ℂ = (‖v r‖:ℂ)^2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v r)
    rw [e]
    push_cast
    ring
  intro s _ hs
  rw [integral_const_mul,PlaneGaussian.off_diagonal (Ne.symm hs),mul_zero]

end
end Theory.Droplet.Cell
