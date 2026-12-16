import FromAxioms.FreePropagators

/-!
# The massless endpoint in three spatial dimensions

Use the product norm on momentum coordinates. The Euclidean energy is
at least the maximum of the absolute spatial components. A common
integrable majorant for all real masses loses one power at the origin.
-/
namespace FromAxioms.MomentumEndpoint
noncomputable section
open FreePropagators MeasureTheory Metric Filter

def energy (m : ℝ) (k : Space) :=
  Real.sqrt ((k 0)^2 + (k 1)^2 + (k 2)^2 + m^2)

theorem dispersion (m : ℝ) (k : Space) : Dispersion (energy m k) m k :=
  Real.sq_sqrt (by positivity)

@[fun_prop] theorem continuous_energy (m : ℝ) : Continuous (energy m) := by
  unfold energy
  fun_prop

theorem lower (m : ℝ) (k : Space) : ‖k‖ ≤ energy m k := by
  have h : 0 ≤ energy m k := Real.sqrt_nonneg _
  have he : energy m k ^ 2 = _ := dispersion m k
  refine (pi_norm_le_iff_of_nonneg h).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ h
  rw [sq_abs,he]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (k 0),sq_nonneg (k 1),sq_nonneg (k 2),
    sq_nonneg m]

theorem positive (m : ℝ) : ∀ᵐ k : Space, 0 < energy m k := by
  filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with k hk
  exact (norm_pos_iff.mpr hk).trans_le (lower m k)

def decay (k : Space) := ((1 + ‖k‖) ^ 4)⁻¹
def major (k : Space) := ‖k‖⁻¹ * decay k

theorem decay_small (k : Space) : decay k ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))

theorem major_nonneg (k : Space) : 0 ≤ major k := by unfold major decay; positivity

theorem integrable_decay : Integrable decay := by
  have h : Integrable (fun k : Space => (1 + ‖k‖)^(-(4 : ℕ) : ℝ)) :=
    integrable_one_add_norm (by simp [Space]; norm_num)
  convert h using 1
  funext k
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
  rfl

theorem endpoint : Integrable major := by
  have hm : AEStronglyMeasurable major volume := by
    unfold major decay
    exact Measurable.aestronglyMeasurable (by fun_prop)
  rw [← integrableOn_univ,← Set.union_compl_self (ball (0 : Space) 1),integrableOn_union]
  constructor
  · apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp [Space])
      (by simp [Space]) _ hm
    filter_upwards with k
    rw [Real.norm_of_nonneg (major_nonneg k),one_mul,Real.rpow_neg (by positivity),Real.rpow_one]
    exact mul_le_of_le_one_right (by positivity) (decay_small k)
  · refine integrable_decay.integrableOn.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with k hk
    rw [Set.mem_compl_iff,mem_ball_zero_iff,not_lt] at hk
    rw [Real.norm_of_nonneg (major_nonneg k)]
    exact mul_le_of_le_one_left (by unfold decay; positivity) (inv_le_one_of_one_le₀ hk)

end
end FromAxioms.MomentumEndpoint
