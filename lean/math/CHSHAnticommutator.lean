import math.CHSHDeficit

/-!
# Approximate anticommutation on the tested vector
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {A B : Side H} {v : H}

theorem plus_bound (B : Side H) (u : H) : ‖plus B u‖ ≤ 2 * ‖u‖ := by
  rw [plus_apply,norm_smul,c_norm]
  apply (mul_le_of_le_one_left (norm_nonneg _) r_le).trans
  simpa [two_mul] using norm_add_le (B.Z u) (B.X u)

theorem minus_bound (B : Side H) (u : H) : ‖minus B u‖ ≤ 2 * ‖u‖ := by
  rw [minus_apply,norm_smul,c_norm]
  apply (mul_le_of_le_one_left (norm_nonneg _) r_le).trans
  simpa [two_mul] using norm_sub_le (B.Z u) (B.X u)

theorem anti_exact (B : Side H) (u : H) :
    plus B (minus B u) + minus B (plus B u) = 0 := by
  simp only [plus_apply,minus_apply,map_smul,map_sub,map_add,B.zz,B.xx]
  module

def anti (A : Side H) (v : H) := A.Z (A.X v) + A.X (A.Z v)

theorem anti_error (h : Separated A B) (u : H) :
    anti A u =
      A.Z (A.X u - minus B u) + A.X (A.Z u - plus B u) +
      minus B (A.Z u - plus B u) + plus B (A.X u - minus B u) := by
  have hz : A.Z (minus B u) = minus B (A.Z u) := by
    rw [minus_apply,minus_apply,map_smul,map_sub,h.zz,h.zx]
  have hx : A.X (plus B u) = plus B (A.X u) := by
    rw [plus_apply,plus_apply,map_smul,map_add,h.xz,h.xx]
  simp only [anti,map_sub,hz,hx]
  linear_combination (norm := module) anti_exact B u

theorem sum_four {E : Type*} [SeminormedAddCommGroup E] (a b d e : E) :
    ‖a+b+d+e‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ :=
  (norm_add_le _ _).trans (add_le_add_left
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)

theorem anticommutator (h : Separated A B) {δ : ℝ}
    (hv : ‖v‖ = 1) (hq : 2*√2 - score A B v ≤ δ) : ‖anti A v‖ ≤ 6 * error δ := by
  obtain ⟨hz,hx⟩ := residuals hv hq
  rw [anti_error h]
  apply (sum_four _ _ _ _).trans
  rw [A.Z.norm_map,A.X.norm_map]
  linarith only [hx,hz,minus_bound B (A.Z v - plus B v),plus_bound B (A.X v - minus B v)]

end
end Theory.Rigidity
