import math.WilsonReflection
import math.LoopBounds

/-!
# Reflection inequalities for open paths

An inequality for every continuous real function of each half-path
implies the determinant inequality for a normalized real character.
The character is a sum of rank-one kernels. The two halves can be
integrated on one probability space with an additional weight.
-/
namespace Theory.LoopPair
noncomputable section
set_option autoImplicit false
open MeasureTheory WilsonTransfer

variable {X G : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [TopologicalSpace G] (μ : Measure X) [IsFiniteMeasure μ] (D : C(X,ℝ))
  (u v s t : C(X,G))

def read (K : G → G → ℝ) := ∫ x, D x * K (u x) (s x) ∂μ

theorem add_read {K L : G → G → ℝ} (a : Squares K) (b : Squares L) :
    read μ D u s (fun x y => K x y + L x y) = read μ D u s K + read μ D u s L := by
  unfold read
  simp_rw [mul_add]
  exact integral_add
    ((D.continuous.mul (a.cont.comp (u.continuous.prodMk s.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((D.continuous.mul (b.cont.comp (u.continuous.prodMk s.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

def Test : Prop :=
  ∀ (f : G → ℝ), Continuous f → ∀ a b : ℝ,
    0 ≤ ∫ x, D x * ((a*f (u x)+b*f (v x))*(a*f (s x)+b*f (t x))) ∂μ

theorem test_square (p : Test μ D u v s t) {K : G → G → ℝ} (k : Squares K) (a b : ℝ) :
    0 ≤ read μ D u s K * a^2 + (read μ D u t K + read μ D v s K) * a*b +
      read μ D v t K * b^2 := by
  induction k with
  | basic f h =>
    have z := p f h a b
    have i (w y : C(X,G)) : Integrable (fun x => D x * (f (w x)*f (y x))) μ :=
      (D.continuous.mul ((h.comp w.continuous).mul
        (h.comp y.continuous))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have e (x : X) :
        D x * ((a*f (u x)+b*f (v x))*(a*f (s x)+b*f (t x))) =
          D x*(f (u x)*f (s x))*a^2 + D x*(f (u x)*f (t x))*(a*b) +
          D x*(f (v x)*f (s x))*(a*b) + D x*(f (v x)*f (t x))*b^2 := by ring
    rw [show (∫ x, D x * ((a*f (u x)+b*f (v x))*(a*f (s x)+b*f (t x))) ∂μ) =
        ∫ x, D x*(f (u x)*f (s x))*a^2 + D x*(f (u x)*f (t x))*(a*b) +
          D x*(f (v x)*f (s x))*(a*b) + D x*(f (v x)*f (t x))*b^2 ∂μ from
      integral_congr_ae (Filter.Eventually.of_forall e)] at z
    have i₁ := (i u s).mul_const (a^2)
    have i₂ := (i u t).mul_const (a*b)
    have i₃ := (i v s).mul_const (a*b)
    have i₄ := (i v t).mul_const (b^2)
    rw [integral_add ((i₁.fun_add i₂).fun_add i₃) i₄,integral_add (i₁.fun_add i₂) i₃,
      integral_add i₁ i₂,integral_mul_const,integral_mul_const,integral_mul_const,
      integral_mul_const] at z
    unfold read
    linarith only [z]
  | add h j ih ij =>
    rw [add_read _ _ _ _ h j,add_read _ _ _ _ h j,add_read _ _ _ _ h j,add_read _ _ _ _ h j]
    linarith only [ih,ij]

theorem determinant [Group G] {N : Type} [Fintype N] [DecidableEq N] (R : Colour G N)
    (p : Test μ D u v s t) {l m r : ℝ}
    (uu : (∫ x, D x * R.trace (u x * (s x)⁻¹) ∂μ) = l)
    (uv : (∫ x, D x * R.trace (u x * (t x)⁻¹) ∂μ) = m)
    (vu : (∫ x, D x * R.trace (v x * (s x)⁻¹) ∂μ) = m)
    (vv : (∫ x, D x * R.trace (v x * (t x)⁻¹) ∂μ) = r) :
    m^2 ≤ l*r := by
  refine LoopBounds.square_of_quadratic fun a b => ?_
  have k := test_square μ D u v s t p (R.squares (continuous_id (X := G))) a b
  simp only [read,id_eq,uu,uv,vu,vv] at k
  linarith only [k]

end
end Theory.LoopPair
