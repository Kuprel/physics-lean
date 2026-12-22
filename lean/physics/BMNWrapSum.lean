import physics.BMNWrapTelescope

/-!
# An absolutely convergent sum and a strict sign for the finite-size term
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Filter Topology MeasureTheory Finset Real

theorem mirror_nonpos (q x : ℝ) : mirror q x ≤ 0 := by
  rw [mirror,box_eq,box_eq]
  unfold shifted
  exact div_nonpos_of_nonpos_of_nonneg (by
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (by positivity)

theorem contribution_nonpos (m : ℕ) : contribution m ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity : 0 ≤ 2*π)
  exact integral_nonpos (mirror_nonpos _)

theorem has_sum : HasSum contribution shift := by
  have p (m : ℕ) : 0 ≤ -contribution m := neg_nonneg.mpr (contribution_nonpos _)
  have a := (hasSum_iff_tendsto_nat_of_nonneg p (-shift)).mpr
    (by simpa only [sum_neg_distrib] using limit.neg)
  simpa only [neg_neg] using a.neg

theorem first_value : contribution 0 = -3979944/31213 := by
  rw [charge_eq]
  norm_num [boundary,stair,tip,depth,link,BES.weight]

theorem upper (n : ℕ) : shift ≤ ∑ m ∈ range n, contribution m := by
  apply le_of_tendsto limit
  have k : Antitone (fun i => ∑ m ∈ range i, contribution m) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [sum_range_succ]
    exact add_le_of_nonpos_right (contribution_nonpos i)
  exact (eventually_ge_atTop n).mono fun _ h => k h

theorem shift_lt : shift < -127 := by
  have h := upper 1
  rw [sum_range_one,first_value] at h
  exact lt_of_le_of_lt h (by norm_num)

theorem integrated :
    HasSum (fun m : ℕ => (∫ x, mirror ((m:ℝ)+1) x)/(2*π))
      (324+864*BES.zetaSum 3-1440*BES.zetaSum 5) ∧
    Summable (fun m : ℕ => ∫ x, |mirror ((m:ℝ)+1) x|) := by
  refine ⟨has_sum,?_⟩
  apply (has_sum.summable.mul_left (-(2*π))).congr
  intro m
  rw [contribution,show (fun x => |mirror ((m:ℝ)+1) x|) =
    (fun x => -mirror ((m:ℝ)+1) x) by funext x; exact abs_of_nonpos (mirror_nonpos _ _),
    integral_neg,neg_mul,mul_div_cancel₀ _ (by positivity)]

end
end Theory.PlaneWave.Wrapping
