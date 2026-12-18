import math.LegendreModes

/-!
# Coordinate directions in the tangent plane

Project the three coordinate axes to the tangent plane. Two contractions
of the mixed derivative of a zonal kernel reduce to scalar polynomials
in the original inner product.
-/
namespace Theory.TangentScore
open GrothendieckThree Filter Topology
noncomputable section
open scoped ContDiff

def axis (k : Fin 3) : Vec := fun j => if j = k then 1 else 0

def proj (x : Vec) (k : Fin 3) : Vec := axis k - x k • x

theorem proj_left (x y : Vec) (k : Fin 3) :
    dp (proj x k) y = y k - x k*dp x y := by
  simp only [proj,dp,axis,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp

theorem proj_right (x y : Vec) (k : Fin 3) :
    dp x (proj y k) = x k - y k*dp x y := by
  simpa only [dp,mul_comm] using proj_left y x k

theorem proj_orth (x : Dir) (k : Fin 3) : orth x (proj x.val k) := by
  unfold orth
  rw [proj_right,dp_self,mul_one,sub_self]

theorem proj_smooth (k : Fin 3) : ContDiff ℝ ∞ (fun x : Vec => proj x k) := by
  unfold proj
  fun_prop

theorem proj_trace (x y : Dir) :
    ∑ k, dp (proj x.val k) (proj y.val k) = 1 + (dp x.val y.val)^2 := by
  have e (k) : dp (proj x.val k) (proj y.val k) =
      1 - y.val k*y.val k - x.val k*x.val k + x.val k*y.val k*dp x.val y.val := by
    rw [proj_left,proj_right]
    simp [proj,axis]
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul]
  change (∑ _ : Fin 3, (1:ℝ)) - dp y.val y.val - dp x.val x.val +
    dp x.val y.val * dp x.val y.val = _
  rw [dp_self,dp_self]
  norm_num [pow_two]

theorem proj_cross (x y : Dir) :
    ∑ k, dp x.val (proj y.val k) * dp (proj x.val k) y.val =
      (dp x.val y.val)^3 - dp x.val y.val := by
  let t := dp x.val y.val
  have e (k) : dp x.val (proj y.val k) * dp (proj x.val k) y.val =
      x.val k*y.val k*(1+t^2) - x.val k*x.val k*t - y.val k*y.val k*t := by
    rw [proj_left,proj_right]
    unfold t
    ring
  simp_rw [e]
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul]
  change t*(1+t^2) - dp x.val x.val*t - dp y.val y.val*t = t^3 - t
  rw [dp_self,dp_self]
  ring

theorem proj_weight (x y : Dir) :
    ∑ k, x.val k*dp x.val (proj y.val k) = 1 - (dp x.val y.val)^2 := by
  simp_rw [proj_right,mul_sub,← mul_assoc,Finset.sum_sub_distrib,← Finset.sum_mul]
  change dp x.val x.val - dp x.val y.val*dp x.val y.val = _
  rw [dp_self,pow_two]

theorem proj_weight' (x y : Dir) :
    ∑ k, y.val k*dp (proj x.val k) y.val = 1 - (dp x.val y.val)^2 := by
  simpa only [dp,mul_comm] using proj_weight y x

end
end Theory.TangentScore
