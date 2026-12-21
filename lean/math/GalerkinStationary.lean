import math.GalerkinDefect
import math.Stone

/-!
# Time-independent weak generators on a common domain

Weak well-posedness fixes a unitary group. Every test vector lies
in the strong generator domain, and the strong generator there is
−i times the weak test map. No symmetry assumption is required.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Complex Submodule Stone
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B : D → H} {ψ : ℝ → H}

theorem Equation.shift (h : Equation (fun _ => B) ψ) (s : ℝ) :
    Equation (fun _ => B) (fun t => ψ (t+s)) := by
  intro y t
  exact (h y (t+s)).comp_add_const t s

variable (p : CompleteLaw (fun _ => B))

theorem CompleteLaw.translate (a : ℝ) (x : H) (s t : ℝ) :
    p.evolve a (t+s) x = p.evolve 0 t (p.evolve a s x) :=
  congrFun (p.identify 0 ((p.solves a x).shift s)
    ⟨‖x‖,norm_nonneg _,fun u => p.short _ _ (u+s)⟩
    (x := p.motion a x s) (by rw [zero_add])) t

def CompleteLaw.group : Flow H where
  U := p.evolve 0
  zero x := p.initial 0 x
  add t s x := p.translate 0 x s t
  strong := p.strong 0

theorem CompleteLaw.stationary (s t : ℝ) (x : H) :
    p.evolve s t x = p.group.U (t-s) x := by
  have e := p.translate s x s (t-s)
  rw [sub_add_cancel,show p.evolve s s x = x from p.initial s x] at e
  exact e

theorem CompleteLaw.weak_pair (y : D) (x : (generator p.group).domain) :
    ⟪generator p.group x,y.val⟫_ℂ = ⟪x.val,-I • B y⟫_ℂ := by
  have d := (Stone.at_zero p.group x).inner ℂ (hasDerivAt_const (0 : ℝ) y.val)
  have w : HasDerivAt (fun t => ⟪p.group.U t x.val,y.val⟫_ℂ)
      ⟪p.group.U 0 x.val,B y⟫_ℂ 0 := p.solves 0 x.val y 0
  have e := d.unique w
  rw [inner_zero_right,zero_add,p.group.zero,inner_smul_left,map_neg,conj_I,neg_neg] at e
  rw [inner_smul_right,← e,← mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]

variable [CompleteSpace H]

theorem CompleteLaw.member (y : D) : (y.val,-I • B y) ∈ (generator p.group).graph := by
  have h := LinearPMap.adjoint_graph_eq_graph_adjoint (Stone.dense p.group)
  rw [LinearPMap.isSelfAdjoint_def.mp (self_adjoint p.group)] at h
  rw [h,mem_adjoint_iff]
  intro u v e
  obtain ⟨x,rfl,rfl⟩ := (generator p.group).mem_graph_iff.mp e
  exact sub_eq_zero.mpr (p.weak_pair y x)

theorem CompleteLaw.derivative (y : D) (t : ℝ) :
    HasDerivAt (fun u => p.group.U u y.val) (-(p.group.U t (B y))) t := by
  obtain ⟨x,h,k⟩ := (generator p.group).mem_graph_iff.mp (p.member y)
  change x.val = y.val at h
  change generator p.group x = -I • B y at k
  have q := Stone.schrodinger p.group x t
  rw [h,k,map_smul,smul_smul,neg_mul_neg,I_mul_I,neg_one_smul] at q
  exact q

end
end Theory.Galerkin
