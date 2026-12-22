import math.GrothendieckThree

/-!
# Real Grothendieck constant of order three

Use all real linear functionals on rectangular correlation tables. A
functional is normalized if its value on each pair of sign vectors is
at most one. Flipping one vector gives the opposite inequality for free.
The supremum over unit vectors is finite without any use of Grothendieck's
inequality in infinite dimension.
-/
namespace Theory.GrothendieckThree
noncomputable section
open Set

variable {m n : ℕ}

def K : ℝ := sSup scores

theorem K_bounds : 1 ≤ K ∧ K ≤ 3 :=
  ⟨le_csSup scores_bounded one_score,csSup_le ⟨1,one_score⟩ (by
    rintro _ ⟨_,_,a,b,F,hf,rfl⟩; exact bound a b hf)⟩

/-- Includes the boundary, even when no finite experiment attains K. -/
theorem threshold {v : ℝ} (hv : 0 ≤ v) : AllLocal v ↔ v ≤ 1 / K := by
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one K_bounds.1
  rw [le_div_iff₀ hk]
  constructor
  · intro h
    rcases hv.eq_or_lt with rfl|hpos
    · simp
    rw [mul_comm,← le_div_iff₀ hpos]
    refine csSup_le ⟨1,one_score⟩ ?_
    rintro _ ⟨m,n,a,b,F,hf,rfl⟩
    rw [le_div_iff₀ hpos,mul_comm]
    simpa only [map_smul,smul_eq_mul] using inequality hf (h m n a b)
  · intro h m n a b
    apply (dual _).mpr
    intro F hf
    rw [map_smul,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (le_csSup scores_bounded ⟨m,n,a,b,F,hf,rfl⟩) hv).trans h

end
end Theory.GrothendieckThree
