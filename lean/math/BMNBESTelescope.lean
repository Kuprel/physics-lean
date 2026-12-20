import math.BMNBESAtom

/-!
# Strict positivity from a telescoping comparison of the sampled derivatives
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology

variable {b s : ℝ}

theorem atom_scale (b : ℝ) (hs : 0 < s) :
    HasDerivAt (fun x => atom (b/x)) (-(2*b^3/(s^2+b^2)^2)) s := by
  convert! (atom_deriv (b/s)).comp s ((hasDerivAt_const s b).div (hasDerivAt_id' s) hs.ne') using 1
  field_simp
  ring

theorem atom_step (hb : 0 < b) (hs : 0 < s) :
    s*(atom (b/s)-atom (b/(s+1))) < rate (b/s) := by
  have t (x : ℝ) (hx : x ∈ Icc s (s+1)) : HasDerivAt (fun y => atom (b/y))
      (-(2*b^3/(x^2+b^2)^2)) x := atom_scale _ (hs.trans_le hx.1)
  obtain ⟨x,hx,k⟩ := exists_hasDerivAt_eq_slope (fun y => atom (b/y))
    (fun y => -(2*b^3/(y^2+b^2)^2)) (lt_add_one s)
    (fun y hy => (t y hy).continuousAt.continuousWithinAt)
    (fun y hy => t y (Ioo_subset_Icc_self hy))
  rw [add_sub_cancel_left,div_one,neg_eq_iff_eq_neg,neg_sub] at k
  rw [← k]
  calc
    _ < s*(2*b^3/(s^2+b^2)^2) := by gcongr; exact hx.1
    _ = _ := by rw [rate]; field_simp

def step (b : ℝ) (m : ℕ) := ((m:ℝ)+1)*(sample b m - sample b (m+1))

theorem step_lt (hb : 0 < b) (m : ℕ) : step b m < sampleRate b m := by
  simpa only [step,sample,sampleRate,Nat.cast_add,Nat.cast_one] using
    atom_step hb (show 0 < (m:ℝ)+1 by positivity)

theorem index_sum (hb : 0 ≤ b) : Summable (fun m : ℕ => (m:ℝ)*sample b m) := by
  refine Summable.of_norm_bounded ((weights (by decide : 1 < 2)).mul_left (b^3)) ?_
  intro m
  rw [norm_mul,Real.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (sample_bound hb m) (Nat.cast_nonneg m)).trans
  calc
    _ ≤ ((m:ℝ)+1)*(b^3*weight 3 m) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) (weight_pos _ _).le)
    _ = _ := by unfold weight; field_simp

theorem step_sum (hb : 0 ≤ b) : HasSum (step b) (∑' m, sample b m) := by
  let f (m : ℕ) := (m:ℝ)*sample b m
  have k : Summable f := index_sum hb
  have a := (summable_nat_add_iff 1).mpr k
  have e : ∑' m, f (m+1) = ∑' m, f m := by
    simpa only [Finset.sum_range_one,show f 0 = 0 by simp [f],zero_add] using
      k.sum_add_tsum_nat_add 1
  have u := (k.hasSum.add (sample_sum hb).hasSum).sub a.hasSum
  rw [e,add_sub_cancel_left] at u
  convert! u using 1
  funext m
  simp only [step,f,Nat.cast_add,Nat.cast_one]
  ring

theorem rate_strict (hb : 0 < b) : ∑' m, sample b m < ∑' m, sampleRate b m := by
  have a := step_sum hb.le
  rw [← a.tsum_eq]
  exact a.summable.tsum_lt_tsum (fun m => (step_lt hb m).le) (step_lt hb 0) (rate_sum hb.le)

end
end Theory.PlaneWave.BES
