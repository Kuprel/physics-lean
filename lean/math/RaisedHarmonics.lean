import math.SphericalGradient

/-!
# Raising a smooth realization of the Legendre kernel

For each old feature f take the three components of (n+1)xf − ∇ₛf.
The contraction of their Gram matrix reduces, by the Legendre
equation, to (n+1)(2n+1) times the next Legendre kernel.
-/
namespace Theory.TangentScore
open GrothendieckThree Filter Topology
noncomputable section
open scoped ContDiff

variable {ι : Type*} [Fintype ι] {f : ι → Vec → ℝ} {D : ι → Vec → Vec →L[ℝ] ℝ} {n : ℕ}

def raiseRaw (n : ℕ) (f : ι → Vec → ℝ) (D : ι → Vec → Vec →L[ℝ] ℝ)
    (k : Fin 3) (i : ι) (x : Vec) :=
  ((n:ℝ)+1)*x k*f i x - D i x (proj x k)

theorem proj_gradient (h : Features (P n) f D) (x y : Dir) :
    ∑ k, ∑ i, D i x.val (proj x.val k) * D i y.val (proj y.val k) =
      (1 - (dp x.val y.val)^2)*Q n (dp x.val y.val) +
      (n:ℝ)*(n+1)*dp x.val y.val*P n (dp x.val y.val) := by
  have hp := fun t => (derivatives n t).1
  have hq := fun t => (derivatives n t).2
  simp_rw [h.mixed hp hq (proj_orth x _) (proj_orth y _),mul_assoc (R n _)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,proj_trace,proj_cross]
  linear_combination dp x.val y.val * equation n (dp x.val y.val)

theorem weighted (h : Features (P n) f D) (x y : Dir) :
    ∑ k, ∑ i, raiseRaw n f D k i x.val * raiseRaw n f D k i y.val =
      ((n:ℝ)+1)*(2*n+1)*P (n+1) (dp x.val y.val) := by
  let t := dp x.val y.val
  let a := (n:ℝ)+1
  have e (k i) : raiseRaw n f D k i x.val * raiseRaw n f D k i y.val =
      a^2*(x.val k*y.val k)*(f i x.val*f i y.val) -
      a*x.val k*(D i y.val (proj y.val k)*f i x.val) -
      a*y.val k*(D i x.val (proj x.val k)*f i y.val) +
      D i x.val (proj x.val k)*D i y.val (proj y.val k) := by
    unfold raiseRaw a
    ring
  have hp := fun z => (derivatives n z).1
  have e₁ (k) : ∑ i, D i y.val (proj y.val k)*f i x.val =
      Q n t * dp x.val (proj y.val k) := by
    simpa only [t,dp,mul_comm] using h.first hp (proj_orth y k) x
  have e₂ (k) : ∑ i, D i x.val (proj x.val k)*f i y.val =
      Q n t * dp (proj x.val k) y.val := h.first hp (proj_orth x k) y
  simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    h.gram,e₁,e₂]
  have eq (b c : ℝ) : a*b*(Q n t*c) = a*Q n t*(b*c) := by ring
  simp_rw [eq]
  rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
      proj_weight,proj_weight',proj_gradient h,nextP]
  change a^2*t*P n t - a*Q n t*(1-t^2) - a*Q n t*(1-t^2) +
    ((1-t^2)*Q n t + (n:ℝ)*(n+1)*t*P n t) = a*(2*(n:ℝ)+1)*(t*P n t+(t^2-1)*Q n t/a)
  unfold a
  field_simp
  ring

end
end Theory.TangentScore
