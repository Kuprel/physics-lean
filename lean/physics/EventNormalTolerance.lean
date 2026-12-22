import physics.EventNormalCrossing

/-!
# Tolerances on the two extra probabilities

Allow independent absolute errors of a millionth in their natural
logarithms. The predicted unused probability is controlled in the
same units. No common gain is assumed for these two comparisons.
-/
namespace Theory.EventGeometry.Spherical.Normal
noncomputable section
open Real Set JacobiEvolution

def Close (x : ℝ) := |log x - log common| ≤ 0.000001

theorem Close.cost {x : ℝ} (h : Close x) :
    |Relational.cost x - 2429/1944| ≤ 1/3000000 := by
  rw [← nominal,Relational.cost,Relational.cost,← sub_div,neg_sub_neg,abs_div,abs_of_pos pi_pos,
    abs_sub_comm,div_le_iff₀ pi_pos]
  exact le_trans h (by linarith only [pi_gt_three])

namespace PairLaw
variable {v b x y z : ℝ}

theorem drift_window (h : PairLaw v b x y z) (a : Close x) (d : Close y) :
    (1/2-1/3000000)^2 ≤ b^2 ∧ b^2 ≤ (1/2+1/3000000)^2 := by
  have e := abs_le.mp a.cost
  have f := abs_le.mp d.cost
  have k := h.signed
  rw [response] at k
  have l : 1/2-1/3000000 ≤ -b := by linarith only [e,f,k]
  have u : -b ≤ 1/2+1/3000000 := by linarith only [e,f,k]
  rw [← neg_sq b]
  exact ⟨pow_le_pow_left₀ (by norm_num) l 2,pow_le_pow_left₀ (by linarith only [l]) u 2⟩

theorem tide_window (h : PairLaw v b x y z) (a : Close x) (d : Close y) :
    0.0020549 ≤ v ∧ v ≤ 0.0020603 := by
  obtain ⟨l,u⟩ := h.drift_window a d
  have e := abs_le.mp a.cost
  have f := h.costs.1
  have p : 0 < b^2 := lt_of_lt_of_le (by norm_num) l
  constructor
  · apply (mul_le_mul_iff_left₀ p).mp
    linarith only [l,e,f]
  · apply (mul_le_mul_iff_left₀ p).mp
    linarith only [u,e,f]

theorem target_window (h : PairLaw v b x y z) (a : Close x) (d : Close y) :
    |log z - log reserve| ≤ 0.0000022 := by
  obtain ⟨l,u⟩ := h.drift_window a d
  obtain ⟨p,q⟩ := h.tide_window a d
  have e := pow_le_pow_left₀ (by norm_num) p 2
  have f := pow_le_pow_left₀ (by linarith only [p]) q 2
  have k := mul_le_mul (sub_le_sub p f) l (sq_nonneg _) (by linarith only [p,f])
  have m := mul_le_mul (sub_le_sub q e) u (sq_nonneg _) (by norm_num)
  rw [h.other,reserve,log_exp,log_exp,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left k pi_pos.le,
    mul_le_mul_of_nonneg_left m pi_pos.le,pi_lt_d4,pi_pos]

end PairLaw
end
end Theory.EventGeometry.Spherical.Normal
