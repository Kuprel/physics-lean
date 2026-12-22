import math.QuadrupoleAverage
import physics.AngularMoments

/-! # Solid-angle average of the squared TT tensor -/
namespace Theory.QuadrupoleAverage
open Matrix SolidAngle
open TransverseTrace (TT M value)
noncomputable section

theorem product (Q : M) (i j : Fin 3) :
    average ((n i * n j) * along Q) =
      (δ i j * trace Q + Q i j + Q j i)/15 := by
  simp only [along,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,four]
  simp only [← mul_div_assoc,← Finset.sum_div]
  congr 1
  simp only [mul_add,Finset.sum_add_distrib]
  have tr : (∑ x, ∑ y, Q x y * (δ i j * δ x y)) = δ i j * trace Q := by
    simp only [mul_left_comm (Q _ _) (δ i j),← Finset.mul_sum]
    simp [δ, trace,mul_ite]
  rw [tr]
  simp [δ,mul_ite,ite_mul]

theorem square (Q : M) (hs : Qᵀ = Q) (ht : trace Q = 0) :
    average (along Q ^ 2) = 2 * trace (Q*Q) / 15 := by
  rw [sq]
  conv_lhs => arg 2; lhs; unfold along
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,product,ht,
    mul_zero,zero_add,TransverseTrace.norm_sq hs,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [show Q j i = Q i j from congrArg (fun B : M => B i j) hs]
  ring

theorem angular (Q : M) (hs : Qᵀ = Q) (ht : trace Q = 0) :
    average (pattern Q) = (2/5) * ∑ i, ∑ j, Q i j ^ 2 := by
  rw [pattern,map_add,map_sub,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,unit,along_avg,square Q hs ht,TransverseTrace.norm_sq hs]
  ring

end
end Theory.QuadrupoleAverage
