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

def pattern (Q : M) : A :=
  trace (Q*Q) • (1:A) - (2:ℝ) • along (Q*Q) + (1/2:ℝ) • (along Q ^ 2)

theorem projected (Q : M) (hs : Qᵀ = Q) (ht : trace Q = 0) (x : S) :
    pattern Q x = ∑ i, ∑ j, (TT (ray x) Q i j)^2 := by
  rw [← TransverseTrace.norm_sq (TransverseTrace.properties (unit_ray x) hs).1,
    TransverseTrace.contraction (unit_ray x) ht]
  simp [pattern,along_apply]
  ring

end
end Theory.QuadrupoleAverage
