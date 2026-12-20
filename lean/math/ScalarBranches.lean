import math.ScalarMixing
import math.AdSNorm

/-!
# The admissible power-law branches of the coupled system

Normalizability in the Jacobi family leaves Δ=k or k+8. At k=2
the two indicial roots of the light field coincide. The chosen
Jacobi family has no logarithmic boundary term.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open AdSNormal

inductive Branch
  | s
  | t
deriving DecidableEq

def offset : Branch → ℕ
  | .s => 0
  | .t => 8

def mass (k : ℝ) : Branch → ℝ
  | .s => light k
  | .t => heavy k

def potentialPart : Branch → ℂ
  | .s => -1
  | .t => 1

def metricPart (k : ℝ) : Branch → ℂ
  | .s => 10*k
  | .t => 10*((k:ℂ)+4)

theorem polarization (k : ℝ) (c : Branch) :
    Mixed k (mass k c) (potentialPart c) (metricPart k c) := by
  cases c <;>
    simp only [Mixed,firstResidual,secondResidual,eigen,mass,potentialPart,metricPart,
      light,heavy] <;> push_cast <;> constructor <;> ring

theorem mass_dimension (k : ℝ) (c : Branch) :
    (k + offset c)*(k + offset c - 4) = mass k c := by
  cases c <;> norm_num [mass,light,heavy,offset]
  ring

theorem bf_bound {k : ℝ} (hk : 2 ≤ k) (c : Branch) :
    -4 ≤ mass k c ∧ (mass k c = -4 ↔ c = .s ∧ k = 2) := by
  rw [← mass_dimension]
  cases c
  · simp only [offset,Nat.cast_zero,add_zero,true_and]
    exact ⟨by nlinarith,⟨fun e => by nlinarith,by rintro rfl; norm_num⟩⟩
  · norm_num [offset]
    constructor
    · nlinarith
    exact ⟨fun e => by exfalso; nlinarith,fun e => nomatch e.1⟩

variable {k : ℕ}

theorem admissible (hk : 2 ≤ k) (c : Branch) (l r : ℕ) (Δ : ℝ) :
    (Δ*(Δ-4) = mass k c ∧ Normalizable 4 (mode 4 l Δ r)) ↔ Δ = k + (offset c:ℝ) := by
  rw [← mass_dimension,mode_normalizable _ _ _ (by unfold right; positivity),left]
  constructor
  · rintro ⟨e,h⟩
    have z : (Δ - (k + (offset c:ℝ))) * (Δ + (k + (offset c:ℝ))-4) = 0 := by
      linear_combination e
    rcases mul_eq_zero.mp z with d|d
    · exact sub_eq_zero.mp d
    rcases (show k + offset c = 2 ∨ 3 ≤ k + offset c by omega) with low|high
    · have a : (k:ℝ) + offset c = 2 := by exact_mod_cast low
      linarith
    have a : 3 ≤ (k:ℝ) + offset c := by exact_mod_cast high
    linarith
  · rintro rfl
    have a : (2:ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨rfl,by linarith [Nat.cast_nonneg (α := ℝ) (offset c)]⟩

theorem admissible_spectrum (hk : 2 ≤ k) (l r : ℕ) (Δ : ℝ) :
    ((∃ B H, (B ≠ 0 ∨ H ≠ 0) ∧ Mixed k (Δ*(Δ-4)) B H) ∧
      Normalizable 4 (mode 4 l Δ r)) ↔ Δ = k ∨ Δ = k+8 := by
  rw [spectrum (by exact_mod_cast hk),or_and_right]
  change (_ = mass k .s ∧ _) ∨ (_ = mass k .t ∧ _) ↔ _
  rw [admissible hk,admissible hk]
  norm_num [offset]

end
end Theory.KaluzaKlein
