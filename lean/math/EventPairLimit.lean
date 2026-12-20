import math.EventPairCount

/-!
# Exact dimension threshold with unknown gains

One independent coordinate per row other than a reference row can
encode any strictly positive table when row and column gains are
free. For Jacobi records the lower bound attains this value.
-/

namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open Real
open scoped Matrix.Norms.Operator

variable {m d : ℕ}

theorem flexible (p : Record m) (h : ∀ i j, 0 < entry p i j) (n : 2*m ≤ d+1) :
    Fits p d := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Label m) ≤ Fintype.card (Option (Fin d)) from by
      simpa [Label,two_mul] using n)
  let L := Function.extend f (fun i j => log (entry p i j)) (fun _ _ => 0)
  let x (i : Label m) (k : Fin d) : ℝ := if f i = some k then 1 else 0
  let y (j : Option (Label m)) (k : Fin d) := (L (some k) j - L none j) / (2*π)
  refine ⟨x,y,(fun i => exp (π * ∑ k, (x i k)^2)),
    (fun j => exp (L none j + π * ∑ k, (y j k)^2)),fun _ => exp_pos _,fun _ => exp_pos _,?_⟩
  intro i j
  have a : L (f i) j = log (entry p i j) := by simp only [L,f.injective.extend_apply]
  have b : 2*π * ∑ k, x i k * y j k = log (entry p i j) - L none j := by
    rw [← a]
    cases e : f i with
    | none => simp [x,e]
    | some k =>
      simp [x,e,y]
      field_simp
  rw [← exp_add,← exp_add,← exp_log (h i j),exp_eq_exp]
  simp_rw [sub_sq,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  linarith only [b]

variable [NeZero m] (F : Tidal m) (t : ℝ)

theorem positive (i : Label m) (j : Option (Label m)) :
    0 < entry (sample F t) i j := by
  rw [sample_eq]
  rcases j with _ | (j|j) <;> cases i <;> exact exp_pos _

theorem fit_iff : Fits (sample F t) d ↔ 2*m ≤ d+1 := by
  refine ⟨fun f => ?_,flexible _ (positive F t)⟩
  simpa only [full_rank] using f.bound

theorem pairs_iff : Fits (sample F t) (2*d) ↔ m ≤ d := by
  rw [fit_iff]
  omega

end
end Theory.JacobiEvolution.Coupled.Full
