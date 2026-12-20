import math.StoneConverse

/-!
# Positive energy on the Cayley spectrum

Assume only nonnegativity of the quadratic form on the strong
derivative domain. Pull the bounded positive operator R* B back
through the faithful continuous functional calculus. Its scalar
value is the numerator of the real part of b/r.
-/
namespace Theory.TimeEdge
noncomputable section
set_option autoImplicit false
open Stone StoneSpectral
open scoped InnerProductSpace ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [TopologicalSpace X] [CompactSpace X]

def Positive (F : Flow H) :=
  ∀ x : (generator F).domain, 0 ≤ (⟪generator F x,x.val⟫_ℂ).re

theorem positive_op (M : Model X H) (h : Positive (flow M)) :
    0 ≤ M.calcOp (star M.r * M.b) := by
  rw [map_mul,map_star,ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_complex]
  intro x
  obtain ⟨y,hy,he⟩ := (LinearPMap.mem_graph_iff _).mp (graph M x)
  change y.val = R M x at hy
  change generator (flow M) y = B M x at he
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  change (↑(⟪B M x,R M x⟫_ℂ).re : ℂ) = ⟪B M x,R M x⟫_ℂ ∧ 0 ≤ (⟪B M x,R M x⟫_ℂ).re
  rw [← hy,← he]
  refine ⟨Complex.conj_eq_iff_re.mp ?_,h y⟩
  rw [inner_conj_symm]
  exact (Stone.symmetric (flow M) y y).symm

theorem ratio_of_pos {r b : ℂ} (h : 0 ≤ star r * b) : 0 ≤ (b / r).re := by
  have p := (Complex.nonneg_iff.mp h).1
  rw [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im] at p
  rw [Complex.div_re,← add_div]
  exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

open StoneConverse

theorem cayley_positive {A : H →ₗ.[ℂ] H} (s : IsSelfAdjoint A)
    (h : Positive (flow (model s))) (z : spec s) :
    0 ≤ ((model s).b z / (model s).r z).re := by
  have p : (0 : C(↥(spec s),ℂ)) ≤ star (model s).r * (model s).b :=
    (cfcHom_nonneg_iff (R := ℂ) (normal s)).mp (positive_op (model s) h)
  exact ratio_of_pos (p z)

end
end Theory.TimeEdge
