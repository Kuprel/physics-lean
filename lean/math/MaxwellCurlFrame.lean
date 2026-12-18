import math.MaxwellMovingFrame

/-!
# Frame derivatives in the two curl equations
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

def curlMatrix (M : Array3) (p : Event) : Mat :=
  of fun i j => dir (axis (i+1)) (fun x => M x (i+2) j) p -
    dir (axis (i+2)) (fun x => M x (i+1) j) p

theorem Smooth3.curl {M : Array3} (hm : Smooth3 M) : Smooth3 (curlMatrix M) :=
  fun i j => (smooth_dir _ (hm (i+2) j)).sub (smooth_dir _ (hm (i+1) j))

theorem curl_sum (v : Index → Space) (i) :
    (∑ k, (unit k) ⨯₃ (v k)) i = v (i+1) (i+2) - v (i+2) (i+1) := by
  simp [Finset.sum_apply,cross_at,unit,Pi.single_apply]

theorem eval_rot (u : Triplet) (p : Event) :
    eval3 (rot u) p = ∑ k, (unit k) ⨯₃ (eval3 (diff (axis k) u) p) := by
  ext i
  rw [curl_sum]
  rfl

theorem curl_aux (M : Array3) (p) (x : Space) :
    (∑ k, unit k ⨯₃ (dmatrix (axis k) M p *ᵥ x)) = curlMatrix M p *ᵥ x := by
  ext i
  rw [curl_sum]
  simp only [dmatrix,curlMatrix,mulVec,of_apply,dotProduct,sub_mul,Finset.sum_sub_distrib]

theorem curl_frame {M : Array3} {u : Triplet} (hm : Smooth3 M) (hu : Regular u) (p) :
    eval3 (rot (apply3 M u)) p = curlMatrix M p *ᵥ eval3 u p +
      ∑ k, unit k ⨯₃ (M p *ᵥ eval3 (diff (axis k) u) p) := by
  rw [eval_rot]
  simp_rw [eval_diff hm hu,map_add,Finset.sum_add_distrib,curl_aux]

theorem block_apply (Z : Mat) (k : Index) (x : Space) :
    Z *ᵥ (unit k ⨯₃ (Zᵀ *ᵥ x)) = (of (block Z k)) *ᵥ x := by
  rw [mulVec_transpose,vecMul_eq_sum,map_sum]
  ext i
  change Z i ⬝ᵥ _ = ∑ j, block Z k i j * x j
  rw [dotProduct_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,dotProduct_smul,smul_eq_mul,mul_comm]
  rfl

namespace Frame
variable (F : Frame)

def H : Array3 := fun p => F.Z p * dmatrix T F.W p
def R : Array3 := fun p => F.Z p * curlMatrix (fun q => (F.Z q)ᵀ) p

def crossTerm (u : Triplet) (p) :=
  F.R p *ᵥ eval3 u p + ∑ k,
    (of (block (F.Z p) k)) *ᵥ eval3 (diff (axis k) u) p

theorem smooth_H : Smooth3 F.H := F.z.mul (F.w.derivative T)
theorem smooth_R : Smooth3 F.R := F.z.mul F.z.transpose.curl

theorem spatial {u : Triplet} (hu : Regular u) (p) :
    F.Z p *ᵥ eval3 (rot (apply3 (fun q => (F.Z q)ᵀ) u)) p = F.crossTerm u p := by
  rw [curl_frame F.z.transpose hu,mulVec_add,mulVec_mulVec,mulVec_sum]
  simp only [block_apply,crossTerm,R]

end Frame

end
end Theory.CurvedMaxwell
