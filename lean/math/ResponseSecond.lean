import math.SpatialExpansion

/-!
# Second-order conservation in the interaction picture

For a self-adjoint drive the real part of the quadratic vacuum
response is minus half the squared norm of the first-order vector.
Only the first two differential equations are needed.
-/
namespace Theory.ScatteringResponse
noncomputable section
set_option autoImplicit false
open SchrodingerMath SchrodingerMath.Series
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : Stone.Flow H) {V : ℝ → H →L[ℂ] H}

theorem pulse_skew (h : ∀ t, (V t).toLinearMap.IsSymmetric) (t : ℝ) (x y : H) :
    ⟪pulse F V t x,y⟫_ℂ = -⟪x,pulse F V t y⟫_ℂ := by
  have e : ⟪Interaction.rotate F V t x,y⟫_ℂ = ⟪x,Interaction.rotate F V t y⟫_ℂ :=
    Interaction.rotate_symm F h t x y
  simp only [pulse,smul_apply,inner_smul_left,inner_smul_right,e,
    map_neg,Complex.conj_I]
  ring

variable [CompleteSpace H]

def linearTerm (V : ℝ → H →L[ℂ] H) (x : H) (R : ℝ) := term (pulse F V) (-R) x 1 R

theorem second_order (hc : Regular V) (hs : ∀ t, (V t).toLinearMap.IsSymmetric)
    (x : H) (R : ℝ) :
    coefficient F V x R 2 + conj (coefficient F V x R 2) +
      ⟪linearTerm F V x R,linearTerm F V x R⟫_ℂ = 0 := by
  let y := term (pulse F V) (-R) x 1
  let z := term (pulse F V) (-R) x 2
  have a := regular F V hc
  have p (t : ℝ) : HasDerivAt y (pulse F V t x) t := term_rate _ _ a 0 t
  have q (t : ℝ) : HasDerivAt z (pulse F V t (y t)) t := term_rate _ _ a 1 t
  have d (t : ℝ) : HasDerivAt
      (fun s => ⟪x,z s⟫_ℂ + ⟪z s,x⟫_ℂ + ⟪y s,y s⟫_ℂ) 0 t := by
    have c := hasDerivAt_const t x
    apply (((c.inner ℂ (q t)).add ((q t).inner ℂ c)).add ((p t).inner ℂ (p t))).congr_deriv
    simp only [inner_zero_left,inner_zero_right,pulse_skew F hs]
    abel
  rw [coefficient,inner_conj_symm]
  refine (is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) R (-R)).trans ?_
  simp [y,z,term]

theorem loss (hc : Regular V) (hs : ∀ t, (V t).toLinearMap.IsSymmetric)
    (x : H) (R : ℝ) :
    2 * (coefficient F V x R 2).re = -‖linearTerm F V x R‖^2 := by
  have e := congrArg Complex.re (second_order F hc hs x R)
  have b (y : H) : (⟪y,y⟫_ℂ).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
  simp only [Complex.add_re,Complex.conj_re,Complex.zero_re,b] at e
  linarith

end
end Theory.ScatteringResponse
