import math.MaxwellJacobian

/-!
# Curl commutes with the pullback of spatial one-forms
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

open Set Filter Topology
def pullForm (φ : Transition) (u : Triplet) := apply3 (coframe φ) (compose3 φ u)

def pullFlux (φ : Transition) (u : Triplet) := apply3 (adj φ) (compose3 φ u)

variable {φ : Transition} {p : Event} {u : Triplet}

/-- The two Jacobian factors in the derivative of a covector give
the signed area transformation of its curl. -/
theorem area_change (J : Mat) (a : Index → Space) (i : Index) :
    (∑ j, J j (i+2) * (∑ k, J k (i+1) * a k j)) -
    (∑ j, J j (i+1) * (∑ k, J k (i+2) * a k j)) =
    (J.adjugate *ᵥ (fun k => a (k+1) (k+2) - a (k+2) (k+1))) i := by
  simp only [mulVec,dotProduct,Fin.sum_univ_three,adj_entry,cross_apply,transpose_apply]
  change _ = _ * (a 1 2 - a 2 1) + _ * (a 2 0 - a 0 2) + _ * (a 0 1 - a 1 0)
  simp
  ring

theorem curl_pull (h : ContDiffAt ℝ ∞ φ p.2) (hu : RegularAt u (liftSpace φ p)) :
    eval3 (rot (pullForm φ u)) p =
      (jac φ p.2).adjugate *ᵥ eval3 (rot u) (liftSpace φ p) := by
  rw [pullForm,curl_frame_at (coframe_smooth h) (compose3_smooth h hu),
    curl_jac h,zero_mulVec,zero_add]
  ext i
  rw [curl_sum]
  simp only [mulVec,dotProduct,coframe,liftMat,transpose_apply,eval3,diff,diff_space h hu]
  exact area_change (jac φ p.2) (fun k j => dir (axis k) (u j) (liftSpace φ p)) i

theorem time_pull (h : ContDiffAt ℝ ∞ φ p.2) (hu : RegularAt u (liftSpace φ p)) :
    eval3 (diff T (pullFlux φ u)) p =
      (jac φ p.2).adjugate *ᵥ eval3 (diff T u) (liftSpace φ p) := by
  rw [pullFlux,eval_diff_at (adj_at h) (compose3_smooth h hu),adj_time h,
    zero_mulVec,zero_add,diff_time h hu]
  rfl

theorem regular_pull (h : ContDiffAt ℝ ∞ φ p.2) (hu : RegularAt u (liftSpace φ p)) :
    RegularAt (pullFlux φ u) p := (adj_at h).apply (compose3_smooth h hu)

theorem eval_form (φ u p) : eval3 (pullForm φ u) p =
    (jac φ p.2)ᵀ *ᵥ eval3 u (liftSpace φ p) := eval_apply3 ..

theorem eval_flux (φ u p) : eval3 (pullFlux φ u) p =
    (jac φ p.2).adjugate *ᵥ eval3 u (liftSpace φ p) := eval_apply3 ..

end
end Theory.CurvedMaxwell
