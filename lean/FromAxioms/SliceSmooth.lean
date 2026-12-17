import FromAxioms.SliceMaps
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Differentiable spatial sections

Taking a derivative in time commutes with restriction. A scalar
mean-value bound is uniform over the spatial variable because the
candidate derivative is continuous in the weighted supremum norm.
-/
namespace FromAxioms.SliceSmooth
open Filter Topology Metric Asymptotics LineDeriv
open BulkDistribution (Plane Test)
open SliceMaps (Spatial restrict)
noncomputable section

theorem derivative (F G : ℝ → Spatial) (c : Continuous G)
    (h : ∀ x u : ℝ, HasDerivAt (fun t => (F t).val x) ((G u).val x) u)
    (s : ℝ) : HasDerivAt F (G s) s := by
  refine (hasDerivAt_iff_isLittleO (f := F) (f' := G s) (x := s)).mpr ?_
  rw [isLittleO_iff]
  intro ε p
  obtain ⟨δ,q,b⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := s)) ε p
  filter_upwards [ball_mem_nhds s q] with u hu
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
  let f := fun t : ℝ => (F t).val x - (t-s) * (G s).val x
  have d (t : ℝ) : HasDerivAt f ((G t).val x - (G s).val x) t := by
    simpa only [one_mul,f] using (h x t).fun_sub (((hasDerivAt_id' t).sub_const s).mul_const ((G s).val x))
  have a (t : ℝ) (k : t ∈ ball s δ) : ‖deriv f t‖ ≤ ε := by
    have e : ‖G t - G s‖ ≤ ε :=
      (dist_eq_norm (G t) (G s)).symm.le.trans (b (mem_ball.mp k)).le
    rw [(d t).deriv]
    exact ((G t - G s).val.norm_coe_le_norm x).trans e
  have r := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (d t).differentiableAt)
    a (convex_ball s δ) (mem_ball_self q) hu
  change ‖(F u).val x - (F s).val x - (u-s)*(G s).val x‖ ≤ ε * ‖u-s‖
  rw [sub_right_comm]
  simpa only [f,sub_self,zero_mul,sub_zero] using r

def time : Test →L[ℝ] Test := lineDerivOpCLM ℝ _ ((1,0) : Plane)
def space : Test →L[ℝ] Test := lineDerivOpCLM ℝ _ ((0,1) : Plane)

theorem time_apply (f : Test) (s x : ℝ) :
    time f (s,x) = fderiv ℝ f (s,x) (1,0) := rfl
theorem space_apply (f : Test) (s x : ℝ) :
    space f (s,x) = fderiv ℝ f (s,x) (0,1) := rfl

theorem point (f : Test) (s x : ℝ) :
    HasDerivAt (fun u => f (u,x)) (time f (s,x)) s := by
  have a : HasDerivAt (fun u => (u,x)) ((1,0) : Plane) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)
  exact (f.hasFDerivAt (s,x)).comp_hasDerivAt s a

theorem continuous (f : Test) : Continuous (fun s => restrict s f) :=
  SliceMaps.continuous.comp (continuous_id.prodMk continuous_const)

theorem smooth (f : Test) (s : ℝ) :
    HasDerivAt (fun u => restrict u f) (restrict s (time f)) s := by
  apply derivative _ (fun u => restrict u (time f)) (continuous _)
  intro x u
  exact (point f u x).const_mul ((1+|x|)^2)

end
end FromAxioms.SliceSmooth
