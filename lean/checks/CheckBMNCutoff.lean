import math.BMNCutoffExample

/-! # Joint limits of finite charge and number of pairs -/
namespace CheckBMNCutoff
open Theory.PlaneWave Theory.PlaneWave.Cutoff Filter Topology
set_option autoImplicit false

/-- In this example there are actual levels whose corrections have
opposite signs, although the charges and selected pair are the same. -/
theorem sign_change :
    Achieved atTop (band 2) charge 1 1 (-2) ∧
      Achieved atTop (band 4) charge 1 1 (1/4) ∧ (-2 : ℝ) < 0 ∧ (0:ℝ) < 1/4 :=
  ⟨below,above,by norm_num,by norm_num⟩

theorem slow_criterion {M J : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hJ : Tendsto J atTop atTop) :
    (∃ e : ℕ → ℝ, (∀ᶠ i in atTop, Modes.Level (M i) 1 (1/(J i:ℝ)) (e i)) ∧
      Tendsto (fun i => J i * (e i - bulkEnergy 1 1)) atTop (𝓝 (-2))) ↔
      Tendsto (fun i => ((M i:ℝ)+1)^2/(J i:ℝ)) atTop (𝓝 0) := by
  simpa only [Achieved,Nat.cast_one,one_pow,mul_one] using
    charge_threshold (by norm_num : (0:ℝ)<1) hM hJ 1

#print axioms Cutoff.factorization
#print axioms two_moments
#print axioms System.singular
#print axioms necessary
#print axioms sufficient
#print axioms separation
#print axioms sum_bound
#print axioms transport
#print axioms primary
#print axioms mixed
#print axioms dominant
#print axioms isolate
#print axioms finite_load
#print axioms critical
#print axioms threshold
#print axioms Scaled.exists_level
#print axioms realizes_iff
#print axioms finite_prediction
#print axioms fast_prediction
#print axioms charge_threshold
#print axioms three_limits
#print axioms sign_change
#print axioms slow_criterion

end CheckBMNCutoff
