import math.RenyiRealization
import math.StrongSubadditivity

/-!
# Reduction of two faithful quantum states to a finite profile

Both spectral bases enter the sum. The operators may fail to
commute. The coefficient of a pair of eigenvalues is the squared
norm of the overlap of the two eigenvectors.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical

open Matrix StrongSubadditivity
open scoped ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ} {α f v : ℝ}

def power (ρ : Matrix ι ι ℂ) (a : ℝ) := cfc (fun x : ℝ => x ^ a) ρ

def petz (ρ σ : Matrix ι ι ℂ) (α : ℝ) :=
  (power ρ α * power σ (1-α)).trace.re

def symmetric (ρ σ : Matrix ι ι ℂ) (α : ℝ) := √(petz σ ρ α * petz ρ σ α)

def quantumAffinity (ρ σ : Matrix ι ι ℂ) :=
  (cfc Real.sqrt ρ * cfc Real.sqrt σ).trace.re

def symD (ρ σ : Matrix ι ι ℂ) (α : ℝ) :=
  (log (petz ρ σ α)/(α-1) + log (petz σ ρ α)/(α-1))/2

theorem trace_sum (p : ρ.PosDef) (q : σ.PosDef) :
    ∃ W P Q : ι × ι → ℝ, (∀ i, 0 ≤ W i) ∧ (∀ i, 0 < P i) ∧ (∀ i, 0 < Q i) ∧
      ∀ g h : ℝ → ℝ, (cfc g ρ * cfc h σ).trace.re =
        ∑ i, W i*(g (P i)*h (Q i)) := by
  let U : Matrix ι ι ℂ := p.isHermitian.eigenvectorUnitary
  let V : Matrix ι ι ℂ := q.isHermitian.eigenvectorUnitary
  refine ⟨fun i => Complex.normSq (rot U V 1 i.1 i.2),
    fun i => p.isHermitian.eigenvalues i.1,fun i => q.isHermitian.eigenvalues i.2,
    fun _ => Complex.normSq_nonneg _,fun i => p.eigenvalues_pos i.1,
    fun i => q.eigenvalues_pos i.2,fun g h => ?_⟩
  rw [p.isHermitian.cfc_eq,q.isHermitian.cfc_eq,Fintype.sum_prod_type]
  have k := trace_weights U V (Unitary.coe_mul_star_self q.isHermitian.eigenvectorUnitary)
    (Unitary.coe_star_mul_self q.isHermitian.eigenvectorUnitary)
    (g ∘ p.isHermitian.eigenvalues) (h ∘ q.isHermitian.eigenvalues)
  refine k.trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  ring

theorem spectral_pair (p : ρ.PosDef) (q : σ.PosDef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    ∃ W P Q : ι × ι → ℝ, Pair W P Q ∧
      quantumAffinity ρ σ = affinity W P Q ∧
      (∀ α, petz ρ σ α = directed W P Q α) ∧
      ∀ α, petz σ ρ α = directed W Q P α := by
  obtain ⟨W,P,Q,n,x,y,h⟩ := trace_sum p q
  refine ⟨W,P,Q,⟨n,x,y,?_,?_⟩,?_,fun α => h _ _,fun α => ?_⟩
  · have j := h id (fun _ => 1)
    rw [cfc_id ℝ ρ p.isHermitian.isSelfAdjoint,cfc_const_one ℝ σ,Matrix.mul_one,t] at j
    simpa using j.symm
  · have j := h (fun _ => 1) id
    rw [cfc_id ℝ σ q.isHermitian.isSelfAdjoint,cfc_const_one ℝ ρ,Matrix.one_mul,u] at j
    simpa using j.symm
  · rw [quantumAffinity,h,affinity]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.sqrt_mul (x i).le]
  rw [petz,Matrix.trace_mul_comm,power,power,h,directed]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (P i ^ (1-α))]

end
end Theory.RenyiRange
