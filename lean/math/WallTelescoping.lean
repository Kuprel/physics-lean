import Mathlib
import math.Irreducible

/-!
# Finding an even shift that changes a gradient overlap

No signs or decay conditions on correlations between detectors
are required. The sum telescopes against the original field.
The error in replacing an odd index by its predecessor is paid
for by a single second difference.
-/
namespace Theory.WallTelescoping
noncomputable section
set_option autoImplicit false

variable {E B W U : ℝ} {N : ℕ} (a : ℕ → ℝ)

theorem select (p : 0 < N) (g : 0 ≤ E+B)
    (s : 8 * ∑ j ∈ Finset.range N, a (j+1) ≤ (N:ℝ)*(E+B))
    (d : ∀ j, 8*(a j-a (j+1)) ≤ E+B) :
    ∃ j : ℕ, 2*j ≤ N ∧ 4*a (2*j) ≤ E+B := by
  have y : ∃ k < N, 8*a (k+1) ≤ E+B := by
    by_contra! h
    have u := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr p.ne')
      (fun k t => h k (Finset.mem_range.mp t))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at u
    exact u.not_ge s
  obtain ⟨k,b,e⟩ := y
  refine ⟨(k+1)/2,by omega,?_⟩
  rcases (show 2*((k+1)/2) = k ∨ 2*((k+1)/2) = k+1 by omega) with l|l
  · rw [l]
    linarith only [e,d k]
  rw [l]
  linarith only [e,g]

theorem even_shift (p : 0 < N) (g : 0 ≤ E+B) (v : E ≤ 2*a 0-B)
    (b : 16*U ≤ E) (w : 16*W ≤ (N:ℝ)^2*E)
    (s : ∀ c : ℝ, 2*c*(∑ j ∈ Finset.range N, a (j+1)) ≤ B+c^2*W)
    (d : ∀ j, 8*(a j-a (j+1)) ≤ B+16*U) :
    ∃ j : ℕ, 2*j ≤ N ∧ E/4 ≤ a 0 - a (2*j) - B/4 := by
  have q : 0 < (N:ℝ) := by exact_mod_cast p
  have k := s (4/N)
  field_simp at k
  have l : 8*(∑ j ∈ Finset.range N, a (j+1)) ≤ (N:ℝ)*(E+B) := by
    apply le_of_mul_le_mul_left _ q
    linarith only [k,w]
  obtain ⟨j,u,h⟩ := select a p g l (fun i => by linarith only [d i,b])
  exact ⟨j,u,by linarith only [v,h]⟩

end
end Theory.WallTelescoping
