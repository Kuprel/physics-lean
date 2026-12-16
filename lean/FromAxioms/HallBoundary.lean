import FromAxioms.HallTransition

/-!
# Boundary cancellation and integrality

The oriented integral of the connection around one cell exponentiates
to a quotient of four corner determinants. Their exact cancellation
does not require a single-valued logarithm on either edge.
-/
namespace FromAxioms.Hall
noncomputable section
open Set Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ContDiff Real
open Adiabatic
variable {n : ℕ}
open MeasureTheory

def boundary (A B : Point → ℂ) :=
  (∫ t in (0:ℝ)..1, B (1,t) - B (0,t)) - (∫ t in (0:ℝ)..1, A (t,1) - A (t,0))

theorem exp_integral {g f : ℝ → ℂ} (hc : Continuous f)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (g t * f t) t) :
    Complex.exp (∫ t in (0:ℝ)..1, f t) * g 0 = g 1 := by
  let R (t : ℝ) := ∫ x in (0:ℝ)..t, f x
  have hr (t : ℝ) : HasDerivAt R (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he (t) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x => Complex.exp (-R x) * g x) 0 t := by
    rw [uIcc_of_le zero_le_one] at ht
    have heq := (hr t).neg.cexp.mul (hd t ht)
    simp only [Pi.neg_apply] at heq
    rw [show Complex.exp (-R t) * -f t * g t + Complex.exp (-R t) * (g t*f t) = 0 by ring] at heq
    exact heq
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 0) he (by simp)
  have hz : R 0 = 0 := by simp [R]
  rw [intervalIntegral.integral_zero,hz,neg_zero,Complex.exp_zero,one_mul,Complex.exp_neg] at h
  rw [← sub_eq_zero.mp h.symm]
  exact mul_inv_cancel_left₀ (Complex.exp_ne_zero _) _

structure Edges (Q : Point → M n) : Prop where
  lr : ∀ t ∈ Icc (0:ℝ) 1, Q (0,t) = Q (1,t)
  bt : ∀ t ∈ Icc (0:ℝ) 1, Q (t,0) = Q (t,1)

namespace Frame
variable {Q : Point → M n} (F : Frame Q)

theorem vertical (h : Edges Q) :
    Complex.exp (∫ t in (0:ℝ)..1, F.form ey (1,t) - F.form ey (0,t)) *
      F.delta (0,0) (1,0) = F.delta (0,1) (1,1) := by
  have hc := (F.form_reg ey).continuous
  exact exp_integral (g := fun t => F.delta (0,t) (1,t))
    ((hc.comp (continuous_const.prodMk continuous_id)).sub
      (hc.comp (continuous_const.prodMk continuous_id))) (fun t ht =>
    F.delta_deriv ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id' t))
      ((hasDerivAt_const t (1:ℝ)).prodMk (hasDerivAt_id' t)) (h.lr t ht))

theorem horizontal (h : Edges Q) :
    Complex.exp (∫ t in (0:ℝ)..1, F.form ex (t,1) - F.form ex (t,0)) *
      F.delta (0,0) (0,1) = F.delta (1,0) (1,1) := by
  have hc := (F.form_reg ex).continuous
  exact exp_integral (g := fun t => F.delta (t,0) (t,1))
    ((hc.comp (continuous_id.prodMk continuous_const)).sub
      (hc.comp (continuous_id.prodMk continuous_const))) (fun t ht =>
    F.delta_deriv ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ)))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (1:ℝ))) (h.bt t ht))

theorem corners (h : Edges Q) : Complex.exp (boundary (F.form ex) (F.form ey)) = 1 := by
  have ha := h.lr 0 (left_mem_Icc.mpr zero_le_one)
  have hb := h.bt 0 (left_mem_Icc.mpr zero_le_one)
  rw [boundary,Complex.exp_sub,div_eq_one_iff_eq (Complex.exp_ne_zero _)]
  apply mul_right_cancel₀ (mul_ne_zero (F.determinant_ne ha) (F.determinant_ne hb))
  rw [← mul_assoc,F.vertical h,mul_comm _ (F.delta (0,0) (0,1)),F.delta_prod hb,
    mul_comm (F.delta (0,0) (1,0)),← mul_assoc,F.horizontal h,mul_comm,F.delta_prod ha]
end Frame


end
end FromAxioms.Hall
