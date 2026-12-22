import math.ConicalExactExample
import math.ConicalPrediction

/-! # Thermal predictions from counting at fixed levels -/
namespace CheckExactEntropy
noncomputable section
set_option autoImplicit false
open Real Theory.ThermalSphere
open Theory.ThermalCircle.Exact

theorem readings :
    period 48 16 (5/16) 3 = 24*π ∧ bias 48 16 (5/16) 3 = 1/48 := by
  have d := responses (by decide : 0 < 48) (by norm_num : (0:ℝ) < 16)
    (by norm_num : (0:ℝ) < 4) one_pos
  have l : chiral 48 4 = 1 := by norm_num [chiral]
  have r : chiral 48 1 = 1/2 := by
    unfold chiral
    rw [show (12:ℝ)*1/↑(48:ℕ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only at d
  rw [l,r,show ((4:ℝ)+1)/16 = 5/16 by norm_num,show (4:ℝ)-1 = 3 by norm_num] at d
  rw [bias,d.1,d.2]
  constructor
  · ring
  · field_simp
    ring

theorem agree :
    Regular 16 24 8 (period 48 16 (5/16) 3)⁻¹ ∧ bias 48 16 (5/16) 3 = voltage 16 24 8 := by
  have h := Example.readings.2.2
  rw [readings.1,readings.2,h.1,h.2.1,one_div]
  exact ⟨rfl,rfl⟩

#print axioms recover
#print axioms moved_cost
#print axioms injective
#print axioms entropy_bound
#print axioms high_energy
#print axioms rounded
#print axioms states_iff
#print axioms identical
#print axioms populated
#print axioms degeneracy_limit
#print axioms exact_quarter
#print axioms Example.two
#print axioms Example.precise
#print axioms Example.cardinal
#print axioms Example.entropy
#print axioms Example.exact_coefficient
#print axioms statistical_eq
#print axioms predict
#print axioms readings
#print axioms agree

end
end CheckExactEntropy
