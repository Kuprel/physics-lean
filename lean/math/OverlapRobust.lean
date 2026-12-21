import math.OverlapQubit
import math.OverlapFamily

/-!
# Qubit exclusion at any prescribed relative error below one

The construction varies with the error budget. The overlaps
approach zero as the tolerance increases. Only one side of each
reported interval is needed for rejection.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ρ σ : Matrix (Fin 2) (Fin 2) ℂ}

variable {r δ : ℝ}

theorem reject (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1)
    (k : 0 < r) (e : ((1+δ)^2+6/5*(1+δ))*r < 1-δ)
    (a : (1-δ)*r^3 ≤ quantumAffinity ρ σ)
    (b : petz ρ σ (3/4) ≤ (1+δ)*r^2)
    (c : petz σ ρ (3/4) ≤ (1+δ)*r^4) : False := by
  obtain ⟨n,w⟩ := qubit p q t u
  have h := (a.trans w).trans (add_le_add (pow_le_pow_left₀ n b 2)
    (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 6/5)))
  linarith only [h,mul_lt_mul_of_pos_right e (pow_pos k 3)]

theorem half_error (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1)
    (a : (1-1/2)*(1/729) ≤ quantumAffinity ρ σ)
    (b : petz ρ σ (3/4) ≤ (1+1/2)*(1/81))
    (c : petz σ ρ (3/4) ≤ (1+1/2)*(1/6561)) : False := by
  apply reject (r:=1/9) (δ:=1/2) p q t u (by norm_num) (by norm_num)
  · linarith only [a]
  · linarith only [b]
  linarith only [c]

theorem relative (d : 0 ≤ δ) (l : δ < 1) :
    ∃ X Y : Matrix (Fin 3) (Fin 3) ℂ,
      X.PosSemidef ∧ Y.PosSemidef ∧ X.trace = 1 ∧ Y.trace = 1 ∧ X*Y = Y*X ∧
      0 < quantumAffinity X Y ∧ 0 < petz X Y (3/4) ∧ 0 < petz Y X (3/4) ∧
      ∀ ρ σ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosSemidef → σ.PosSemidef →
        ρ.trace = 1 → σ.trace = 1 →
        (1-δ)*quantumAffinity X Y ≤ quantumAffinity ρ σ →
        petz ρ σ (3/4) ≤ (1+δ)*petz X Y (3/4) →
        petz σ ρ (3/4) ≤ (1+δ)*petz Y X (3/4) → False := by
  let r := (1-δ)/7
  have k : 0 < r := div_pos (sub_pos.mpr l) (by norm_num)
  have z : r ≤ 1 := by unfold r; linarith only [d]
  have e : ((1+δ)^2 + 6/5*(1+δ))*r < 1-δ := by
    have h : (1+δ)^2 + 6/5*(1+δ) < 7 := by
      have m := pow_le_pow_left₀ (show 0 ≤ 1+δ by positivity)
        (show 1+δ ≤ 2 by linarith) 2
      linarith only [m,l]
    exact (mul_lt_mul_of_pos_right h k).trans_eq (by unfold r; ring)
  obtain ⟨a,b,c⟩ := family k
  refine ⟨_,_,(stateP k z).1,(stateQ k z).1,(stateP k z).2,(stateQ k z).2,?_,
    (pow_pos k 3).trans_eq a.symm,(pow_pos k 2).trans_eq b.symm,
    (pow_pos k 4).trans_eq c.symm,fun ρ σ p q t u => ?_⟩
  · simp only [diagR,diagonal_mul_diagonal]
    congr 1
    ext i
    exact mul_comm _ _
  rw [a,b,c]
  exact reject p q t u k e

end
end Theory.OverlapDimension
