import math.OccupationContinuity

/-!
# Absolute vector integrability of polynomially weighted measurements

On polynomial states, positivity reduces the square of the vector norm
to the diagonal Husimi density. Use the integrable weight (1+|z|²)⁻²
and its polynomial reciprocal to control the first power of the norm.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open MeasureTheory Droplet QuantumField
open scoped ComplexConjugate

variable {n : ℕ}

theorem radial_int (p : Fock (Fin n)) (k : ℕ) :
    Integrable (fun z : ℂ => ‖z‖^k * density p z) := by
  have h := (mixed_integrable p p 0 k).norm
  simp only [pow_zero, one_mul, norm_mul, norm_pow, self, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (nonneg p _)] at h
  exact h

theorem radial_extra (p : Fock (Fin n)) (k : ℕ) :
    Integrable (fun z : ℂ => (‖z‖^2+1)^2 * (‖z‖^k * density p z)) := by
  have h := ((radial_int p (k+4)).add ((radial_int p (k+2)).const_mul 2)).add (radial_int p k)
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply, pow_add]
  ring

theorem reciprocal_bound {x c d : ℝ} (hc : 0 < c) (hx : x^2 ≤ d) :
    x ≤ 1/c + c*d := by
  have m := mul_le_mul_of_nonneg_left hx (sq_nonneg c)
  rw [← sub_le_iff_le_add, le_div_iff₀ hc]
  nlinarith [sq_nonneg (c*x-1), sq_nonneg (c*x)]

theorem vector_int {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {p : Fock (Fin n)}
    (hc : Continuous f) (k : ℕ) (h : ∀ z, ‖f z‖^2 ≤ ‖z‖^k * density p z) :
    Integrable f := by
  refine (weight_integrable.add (radial_extra p k)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  exact reciprocal_bound (by positivity : 0 < (‖z‖^2+1)^2) (h z)

end
end Theory.Husimi
