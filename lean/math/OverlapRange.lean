import math.OverlapDiagonals
import math.OverlapLimits

/-!
# Complete finite-dimensional test at the quarter orders

All admissible triples come from two diagonal three-dimensional
density matrices, including every equality case.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

def possible {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) (f u v : ℝ) :=
  X.PosSemidef ∧ Y.PosSemidef ∧ X.trace = 1 ∧ Y.trace = 1 ∧
    quantumAffinity X Y = f ∧ petz X Y (3/4) = u ∧ petz Y X (3/4) = v

theorem qutrit_iff {f u v : ℝ} :
    (∃ X Y : Matrix (Fin 3) (Fin 3) ℂ, X*Y = Y*X ∧ possible X Y f u v) ↔ Allowed f u v := by
  constructor
  · rintro ⟨_,_,_,p,q,t,h,rfl,rfl,rfl⟩
    exact necessary p q t h
  intro g
  obtain ⟨w,d,e,h,k,p,q,i,j,l,c⟩ := build_nodes g
  have a := lawP_state p q
  have b := lawQ_state p q c
  obtain ⟨m,n,o⟩ := compute h (h.trans k) p q
  refine ⟨_,_,?_,a.1,b.1,a.2,b.2,m.trans j,n.trans i,o.trans l⟩
  simp only [diagR,diagonal_mul_diagonal]
  congr 1
  ext z
  exact mul_comm _ _

theorem compress_three (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    ∃ X Y : Matrix (Fin 3) (Fin 3) ℂ, X*Y = Y*X ∧
      possible X Y (quantumAffinity ρ σ) (petz ρ σ (3/4)) (petz σ ρ (3/4)) :=
  qutrit_iff.mpr (necessary p q t u)

end
end Theory.OverlapDimension
