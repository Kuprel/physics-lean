import math.GalerkinSplice
import math.GraphDeficiency

/-!
# Weak unitary propagation rules out deficiency vectors

The exponential trajectory associated to a deficiency vector need
only be bounded between zero and one. The continuation lemma on this
interval forces its norm to be constant. Invariance of the test
domain under the generator is unnecessary.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Complex Submodule GraphDeficiency
open scoped InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B : D → H} {w : H} {d : ℝ}

theorem exponential_solution (v : ∀ y : D, ⟪w,B y⟫_ℂ = (d:ℂ) * ⟪w,y.val⟫_ℂ) :
    Equation (fun _ => B) (fun t => Real.exp (d*t) • w) := by
  intro y t
  have e := ((((hasDerivAt_id' t).const_mul d).exp).ofReal_comp).mul_const ⟪w,y.val⟫_ℂ
  simp only [← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,v]
  simpa only [mul_one,ofReal_mul,mul_assoc] using e

variable (p : CompleteLaw (fun _ => B))
include p

theorem CompleteLaw.no_exponential (a : d ≠ 0)
    (v : ∀ y : D, ⟪w,B y⟫_ℂ = (d:ℂ) * ⟪w,y.val⟫_ℂ) : w = 0 := by
  have q := p.continuous_solution (exponential_solution v)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const) 0 1
  have h := congrArg (fun y => ‖y‖) q
  simp only [mul_zero,mul_one,Real.exp_zero,one_smul,LinearIsometryEquiv.norm_map,
    norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at h
  by_contra n
  apply a
  apply Real.exp_injective
  rw [Real.exp_zero]
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr n) (h.trans (one_mul _).symm)

variable {G : Submodule ℂ (H × H)} (u : ∀ y : D, (y.val,-I • B y) ∈ G)
include u

theorem CompleteLaw.no_defect : NoDefect G := by
  intro c e x g
  have v (y : D) : ⟪x,B y⟫_ℂ = I * conj c * ⟪x,y.val⟫_ℂ := by
    have k := sub_eq_zero.mp ((mem_adjoint_iff _ _).mp g _ _ (u y))
    change ⟪-I • B y,x⟫_ℂ = ⟪y.val,c • x⟫_ℂ at k
    have j : ⟪x,-I • B y⟫_ℂ = ⟪c • x,y.val⟫_ℂ := by
      rw [← inner_conj_symm,← inner_conj_symm (c • x),k]
    rw [inner_smul_left,inner_smul_right] at j
    rw [mul_assoc,← j,← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]
  rcases e with rfl|rfl
  · apply p.no_exponential (one_ne_zero : (1:ℝ) ≠ 0)
    intro y
    simpa using v y
  apply p.no_exponential (neg_ne_zero.mpr (one_ne_zero : (1:ℝ) ≠ 0))
  intro y
  simpa using v y

theorem CompleteLaw.essential [CompleteSpace H] (s : G ≤ G.adjoint) :
    IsSelfAdjoint G.toLinearPMap.closure := by
  refine GraphDeficiency.essential (p.dense.mono ?_) s (p.no_defect u)
  intro x h
  exact ⟨_,u ⟨x,h⟩⟩

end
end Theory.Galerkin
