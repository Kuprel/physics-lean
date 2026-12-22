import math.StripAverage

/-!
# Recovering the midpoint from the two edges

Apply Cauchy–Goursat to the extended quotient. The horizontal integrals
decay uniformly as the height of the rectangle increases.
-/
namespace Theory.StripIntegral
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology FourierTransform

variable {g h : ℝ → ℂ} {F : ℂ → ℂ} {C : ℝ}

/-- The precise numeric normalisation is immaterial to separation. -/
def mass : ℂ := 2 * ∫ y, w y

theorem midpoint (d : Smooth F)
    (b : ∀ z : ℂ, |z.re| ≤ 1/2 → ‖F z‖ ≤ C) :
    (∫ t, w t * F (1/2 + axis t)) + (∫ t, w t * F (-(1/2) + axis t)) =
      mass * F 0 := by
  have r : Bounded (fun t => F (1/2 + axis t)) :=
    ⟨d.cont.comp_continuous (by unfold axis; fun_prop)
      (fun t => by norm_num [closedMiddle,axis]), C,fun t => b _ (by norm_num [axis])⟩
  have l : Bounded (fun t => F (-(1/2) + axis t)) :=
    ⟨d.cont.comp_continuous (by unfold axis; fun_prop)
      (fun t => by norm_num [closedMiddle,axis]), C,fun t => b _ (by norm_num [axis])⟩
  have er (t : ℝ) : quotient F (1/2 + axis t) =
      w t * F (1/2 + axis t) - w t * F 0 := by
    rw [quotient_eq _ (fun e => by have := congrArg re e; norm_num [axis] at this),
      pole_upper,w,div_eq_inv_mul,mul_sub]
  have el (t : ℝ) : quotient F (-(1/2) + axis t) =
      w t * F 0 - w t * F (-(1/2) + axis t) := by
    rw [quotient_eq _ (fun e => by have := congrArg re e; norm_num [axis] at this),
      pole_lower,w,div_eq_inv_mul,inv_neg]
    ring
  have i := w_int.mul_const (F 0)
  have eq := vertical d b (by simp only [er]; exact r.integrable.sub i)
    (by simp only [el]; exact i.sub l.integrable)
  simp only [er,el,integral_sub r.integrable i,integral_sub i l.integrable,
    integral_mul_const] at eq
  unfold mass
  linear_combination eq

end
end Theory.StripIntegral
