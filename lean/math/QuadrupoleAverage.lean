import math.AngularMoments
import math.TransverseTrace

/-! # Solid-angle average of the squared TT tensor -/
namespace Theory.QuadrupoleAverage
open Matrix SolidAngle
open TransverseTrace (TT M value)
noncomputable section

def along (Q : M) : A := ∑ i, ∑ j, Q i j • (n i * n j)

def ray (x : S) := fun i => x.val i

theorem unit_ray (x : S) : ray x ⬝ᵥ ray x = 1 := by
  simpa [ray,dotProduct,sq, SolidAngle.norm] using
    (EuclideanSpace.real_norm_sq_eq x.val).symm

theorem along_apply (Q : M) (x : S) : along Q x = value Q (ray x) := by
  simp only [along,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    ContinuousMap.mul_apply,n_apply,smul_eq_mul,value,ray,dotProduct,mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem along_avg (Q : M) : average (along Q) = trace Q / 3 := by
  simp only [along,map_sum,map_smul,pair,smul_eq_mul,δ,ite_div,mul_ite,mul_zero,
    zero_div,Finset.sum_ite_eq,Finset.mem_univ,if_true,trace,diag_apply,Finset.sum_div]
  simp [div_eq_mul_inv]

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

def pattern (Q : M) : A :=
  trace (Q*Q) • (1:A) - (2:ℝ) • along (Q*Q) + (1/2:ℝ) • (along Q ^ 2)

theorem projected (Q : M) (hs : Qᵀ = Q) (ht : trace Q = 0) (x : S) :
    pattern Q x = ∑ i, ∑ j, (TT (ray x) Q i j)^2 := by
  rw [← TransverseTrace.norm_sq (TransverseTrace.properties (unit_ray x) hs).1,
    TransverseTrace.contraction (unit_ray x) ht]
  simp [pattern,along_apply]
  ring

theorem angular (Q : M) (hs : Qᵀ = Q) (ht : trace Q = 0) :
    average (pattern Q) = (2/5) * ∑ i, ∑ j, Q i j ^ 2 := by
  rw [pattern,map_add,map_sub,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,unit,along_avg,square Q hs ht,TransverseTrace.norm_sq hs]
  ring

end
end Theory.QuadrupoleAverage
