import math.RenyiSpectrum
import math.PureSpectral

/-!
# Sharp Petz range and commuting qubit realizations

The smaller system preserves the affinity and the specified
symmetrized divergence. The two input matrices need not commute.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical

open Matrix StrongSubadditivity
open scoped ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ} {α f v : ℝ}

theorem quantum_window (p : ρ.PosDef) (q : σ.PosDef) (t : ρ.trace = 1) (u : σ.trace = 1)
    (r : 0 < |2*α-1|) (l : |2*α-1| ≠ 1) :
    0 < quantumAffinity ρ σ ∧
      window |2*α-1| (quantumAffinity ρ σ) (symmetric ρ σ α) := by
  obtain ⟨_,_,_,h,i,j,k⟩ := spectral_pair p q t u
  rw [i,symmetric,j,k]
  exact ⟨h.profile.affinity_pos.trans_eq h.affinity_eq,h.necessary r l⟩

theorem quantum_log (p : ρ.PosDef) (q : σ.PosDef) (t : ρ.trace = 1) (u : σ.trace = 1)
    (α : ℝ) : symD ρ σ α = log (symmetric ρ σ α) / (α-1) := by
  obtain ⟨_,_,_,h,_,j,k⟩ := spectral_pair p q t u
  rw [symD,symmetric,j,k]
  exact h.divergence_eq α

theorem diagonal_product (P Q : ι → ℝ) (g h : ℝ → ℝ) :
    (cfc g (diagR P) * cfc h (diagR Q)).trace.re = ∑ i, g (P i)*h (Q i) := by
  rw [PureSpectral.on_diagonal,PureSpectral.on_diagonal]
  simp only [diagR,Matrix.trace,Complex.re_sum,diag_apply,diagonal_mul,
    diagonal_apply_eq,← Complex.ofReal_mul,Complex.ofReal_re,Function.comp_apply]

theorem diagonal_state {P : ι → ℝ} (p : ∀ i, 0 < P i) (t : ∑ i, 1*P i = 1) :
    (diagR P).PosDef ∧ (diagR P).trace = 1 := by
  refine ⟨Matrix.PosDef.diagonal (fun i => ?_),?_⟩
  · exact_mod_cast p i
  simp only [one_mul] at t
  rw [diagR,trace_diagonal,← Complex.ofReal_sum,t,Complex.ofReal_one]

theorem diagonal_reading (P Q : ι → ℝ) (α : ℝ) :
    petz (diagR P) (diagR Q) α = directed (fun _ => 1) P Q α := by
  rw [petz,power,power,diagonal_product,directed]
  simp only [one_mul]

def qubits (α f v : ℝ) :=
  ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X.PosDef ∧ Y.PosDef ∧ X.trace = 1 ∧ Y.trace = 1 ∧
    X*Y = Y*X ∧ quantumAffinity X Y = f ∧ symmetric X Y α = v

theorem qubits_iff (r : 0 < |2*α-1|) (l : |2*α-1| ≠ 1) (a : 0 < f) :
    qubits α f v ↔ window |2*α-1| f v := by
  constructor
  · rintro ⟨X,Y,p,q,t,u,_,rfl,rfl⟩
    exact (quantum_window p q t u r l).2
  intro k
  obtain ⟨P,Q,h,d,e⟩ := (exact_range r l a).mpr k
  obtain ⟨p,t⟩ := diagonal_state h.left h.ptotal
  obtain ⟨q,u⟩ := diagonal_state h.right h.qtotal
  refine ⟨_,_,p,q,t,u,?_,?_,?_⟩
  · simp only [diagR,diagonal_mul_diagonal]
    congr 1
    ext i
    exact mul_comm _ _
  · rw [quantumAffinity,diagonal_product,← d,affinity]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.sqrt_mul (h.left i).le,one_mul]
  rw [symmetric,diagonal_reading,diagonal_reading]
  exact e

theorem compress_quantum (p : ρ.PosDef) (q : σ.PosDef) (t : ρ.trace = 1) (u : σ.trace = 1)
    (r : 0 < |2*α-1|) (l : |2*α-1| ≠ 1) :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X.PosDef ∧ Y.PosDef ∧ X.trace = 1 ∧ Y.trace = 1 ∧
      X*Y = Y*X ∧ quantumAffinity X Y = quantumAffinity ρ σ ∧ symD X Y α = symD ρ σ α := by
  obtain ⟨a,k⟩ := quantum_window p q t u r l
  obtain ⟨X,Y,P,Q,T,U,c,d,e⟩ := (qubits_iff r l a).mpr k
  exact ⟨X,Y,P,Q,T,U,c,d,by rw [quantum_log P Q T U,quantum_log p q t u,e]⟩

end
end Theory.RenyiRange
