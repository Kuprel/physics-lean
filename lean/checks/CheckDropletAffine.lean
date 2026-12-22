import math.DropletAffineStrict

/-! # Matching every quadratic power correction while missing exact equality -/
namespace AffineChecks
noncomputable section
set_option autoImplicit false
open Theory.Droplet Theory.Giant.Sea Theory.Giant.Comparison FiniteRank Filter Topology

theorem recovered :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (‖Affine.calibrated N (chargeAt (1/2) N)‖^2 -
      ‖Flux.Position.quantized N (chargeAt (1/2) N) 2‖^2)) atTop (𝓝 (1/8)) := by
  have p : (1/2:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  have t := affine_restored (.of_forall (charge_bound p.2)) p (charge_limit p.1.le)
  rw [show (1-(1/2:ℝ))^2/2 = 1/8 by norm_num] at t
  exact t

theorem four :
    ‖Affine.calibrated 4 4‖^2 ≤ 1/15 ∧ (1/15:ℝ) < 10/123 ∧ ‖extremal 4 4 2‖^2 = 10/123 := by
  have e : stepPower 4 4 2 = 1/16 := by
    rw [stepPower,numerator,Flux.quadratic_shape (Flux.cell_pos (by decide)),
      FiniteRank.scaled_eq (by decide) le_rfl]
    norm_num [Nat.ascFactorial]
  have h := nested_bound (show 4 ≤ (4:ℕ) from le_rfl) (by decide : 2 ≤ 4) le_rfl
  rw [e] at h
  refine ⟨?_,by norm_num,?_⟩
  · rw [Affine.power (by decide)]
    push_cast
    linarith
  rw [squared le_rfl (by decide) le_rfl]
  norm_num [strength,dressing,lightWeight,bare,retained,term,Finset.sum_range_succ,
    Finset.sum_Ico_eq_sum_range,Nat.ascFactorial,Nat.descFactorial,Nat.factorial]

def difference (j : ℕ) :=
  ‖extremal (4*j) (2*j) 2‖^2 - ‖Affine.calibrated (4*j) (2*j)‖^2

theorem finite_and_asymptotic :
    (∀ j : ℕ, 0 < j → 0 < difference j) ∧
    ∀ r : ℕ, Tendsto (fun j : ℕ => (4*(j:ℝ))^r * difference j) atTop (𝓝 0) := by
  refine ⟨fun j p => sub_pos.mpr (even_half j p),fun r => ?_⟩
  have a : (1/2:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  have t := affine_all_orders (.of_forall (charge_bound a.2)) a (charge_limit a.1.le) r
  have h : Tendsto (fun j : ℕ => 4*j) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro j
    change j ≤ 4*j
    omega
  apply (t.comp h).congr'
  filter_upwards with j
  have e : chargeAt (1/2) (4*j) = 2*j := by
    rw [chargeAt,Nat.cast_mul,Nat.cast_ofNat,show (1/2:ℝ)*(4*j) = ↑(2*j:ℕ) by
      push_cast; ring,Nat.floor_natCast]
  simp only [Function.comp_apply,e,Nat.cast_mul,Nat.cast_ofNat,difference]

#print axioms Affine.disk_value
#print axioms Affine.coefficients
#print axioms Affine.Represents.unique
#print axioms Affine.Quantization.projection
#print axioms Affine.Quantization.relative_norm
#print axioms Affine.oscillator_iff
#print axioms Affine.example_exists
#print axioms Affine.independent
#print axioms Affine.power
#print axioms affine_light
#print axioms affine_all_orders
#print axioms affine_strict
#print axioms recovered
#print axioms four
#print axioms finite_and_asymptotic

end
end AffineChecks
