import math.Stone
import math.QuantumField
import math.CyclicIsometry
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Reading multiplicities from total families of energy vectors

The family need not be orthogonal within each energy. Finiteness at
a fixed energy rules out extra eigenvectors in the completion. The
eigenvalue equation uses the full strong generator domain.
-/
namespace Theory.EnergyMultiplicities
noncomputable section
set_option autoImplicit false
open QuantumField Submodule Complex
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Stone.Flow E} {a b : ℝ}

def level (F : Stone.Flow E) (a : ℝ) : Submodule ℂ E where
  carrier := {x | ∀ t, F.U t x = phase (-t*a) • x}
  zero_mem' _ := by simp
  add_mem' := by
    intro x y hx hy t
    rw [map_add,hx,hy,smul_add]
  smul_mem' := by
    intro z x hx t
    rw [map_smul,hx,smul_comm]

theorem level_iff (x : E) :
    x ∈ level F a ↔ ∃ h : x ∈ (Stone.generator F).domain,
      Stone.generator F ⟨x,h⟩ = (a:ℂ) • x := by
  constructor
  · intro hx
    have d : HasDerivAt (fun t => F.U t x) (-I • (a:ℂ) • x) 0 := by
      simp_rw [show ∀ t, F.U t x = phase (-t*a) • x from hx]
      have e := phase_derivative ((hasDerivAt_id' (0:ℝ)).neg.mul_const a)
      apply (e.smul_const x).congr_deriv
      simp only [Pi.neg_apply,neg_zero,zero_mul,neg_mul,one_mul,ofReal_neg,smul_smul]
      rw [show phase 0 = 1 by simp [phase],mul_one,mul_comm (a:ℂ)]
    refine ⟨d.differentiableAt,?_⟩
    exact smul_right_injective _ (neg_ne_zero.mpr I_ne_zero)
      ((Stone.at_zero F ⟨x,d.differentiableAt⟩).unique d)
  · rintro ⟨h,e⟩ t
    have z (s : ℝ) : HasDerivAt (fun u => phase (u*a) • F.U u x) 0 s := by
      have w := Stone.schrodinger F ⟨x,h⟩ s
      rw [e,map_smul] at w
      have d := phase_derivative ((hasDerivAt_id' s).mul_const a)
      apply (d.smul w).congr_deriv
      simp only [one_mul,smul_smul]
      module
    have eq := is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt)
      (fun s => (z s).deriv) t 0
    apply smul_right_injective _ (phase_ne_zero (t*a))
    dsimp only
    rw [smul_smul,← phase_add,neg_mul,add_neg_cancel,eq,F.zero,zero_mul]

theorem different {x y : E} (hx : x ∈ level F a) (hy : y ∈ level F b) (h : a ≠ b) :
    ⟪x,y⟫_ℂ = 0 := by
  obtain ⟨u,e⟩ := (level_iff x).mp hx
  obtain ⟨v,f⟩ := (level_iff y).mp hy
  have w := Stone.symmetric F ⟨x,u⟩ ⟨y,v⟩
  rw [e,f,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at w
  exact (mul_eq_mul_right_iff.mp w).resolve_left (Complex.ofReal_injective.ne h)

variable {ι : Type*} {v : ι → E} {q : ι → ℝ}

theorem full_level (total : CyclicIsometry.Total v) (eigen : ∀ i, v i ∈ level F (q i))
    (a : ℝ) [Finite {i // q i = a}] :
    level F a = span ℂ (Set.range fun i : {i // q i = a} => v i.val) := by
  let P := span ℂ (Set.range fun i : {i // q i = a} => v i.val)
  have hp : P ≤ level F a := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi := eigen i.val
    rw [i.property] at hi
    exact hi
  have : FiniteDimensional ℂ P := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  refine le_antisymm (fun x hx => ?_) hp
  have hz : x - P.starProjection x = 0 := by
    apply total
    intro i
    by_cases e : q i = a
    · exact inner_right_of_mem_orthogonal
        (show v i ∈ P from subset_span ⟨⟨i,e⟩,rfl⟩) (sub_starProjection_mem_orthogonal x)
    exact different (eigen i) ((level F a).sub_mem hx (hp (P.starProjection_apply_mem x))) e
  exact starProjection_eq_self_iff.mp (sub_eq_zero.mp hz).symm

end
end Theory.EnergyMultiplicities
