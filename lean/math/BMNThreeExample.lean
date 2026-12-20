import math.BMNThreeRobust
import math.BMNThreeFour

/-!
# The shortest ring and the first large-charge difference for the direct operator
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix Filter Topology Real
variable {J n : ℕ}

theorem four_skew : skew 2 = 0 := by
  have a : wall 2 2 = 0 := by
    funext i
    fin_cases i <;> norm_num [wall,ends,flag]
  simp [skew,a]

theorem four_direct (r t b : ℝ) :
    FromDiagrams 2 r t b ↔ b = 0 ∨ b = 12*t-48*t^2+336*t^3 := by
  have u : (truncated 2 r).total t = matrix 2 t := by
    simp only [Model.total,Model.regular,Model.cubicMatrix,truncated,matrix,chain,
      four_skew,smul_zero,add_zero]
    module
  rw [direct_iff (by decide),u]
  exact (spectrum_iff (by decide : 2 ≤ 2) t b).symm.trans (four_spectrum t b)

theorem four_gap :
    penalty 2 1 = 72*factor 2^3 := by
  have e := Bethe.third_diff 2 1 0 1
  rw [(Bethe.four_coefficients 0).2.2,(Bethe.four_coefficients 1).2.2,sub_zero,
    one_mul] at e
  rw [penalty,← e]
  ring

theorem cubic_rates (n : ℕ) :
    Tendsto (fun J : ℕ => J*(factor J^3*liftEnergy J (angle J n)-(n:ℝ)^6/8))
      atTop (𝓝 ((n:ℝ)^6/2)) ∧
    Tendsto (fun J : ℕ => J*penalty J n) atTop (𝓝 ((n:ℝ)^6/2)) := by
  constructor
  · simpa only [lift_coefficient,sub_zero,one_mul] using Bethe.third_rate n 0
  simpa only [Bethe.third_diff,sub_zero,one_mul,penalty] using
    (Bethe.difference_commutes n).1

theorem first_test (hJ : 2 ≤ J) :
    (∃ f, Path (fun g => FromDiagrams J 1 (factor J*g)) J 1 f ∧
      Tendsto (fun g => (f g-(Bethe.level J 1 g 1-2))/g^3) (𝓝[>] 0) (𝓝 (penalty J 1))) ∧
    0 < penalty J 1 := by
  have h : 2*1 ≤ J := hJ
  have s := schemes hJ 1
  obtain ⟨f,a,b⟩ := s.realize ⟨1,by omega⟩
  have t : Path (fun g => FromDiagrams J 1 (factor J*g)) J 1 f := ⟨a,b.1.1⟩
  refine ⟨⟨f,t,?_⟩,penalty_pos (by decide) h⟩
  simpa only [one_mul] using s.gap (by decide) h (Set.right_mem_Icc.mpr zero_le_one) t

end
end Theory.PlaneWave.ThreeLoop
