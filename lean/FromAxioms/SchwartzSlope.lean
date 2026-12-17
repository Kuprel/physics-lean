import FromAxioms.BulkDistribution
import FromAxioms.SchwartzComplete
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pointwise differentiation of a curve of Schwartz tests

A continuous Schwartz-valued candidate derivative can be verified
pointwise. Every difference quotient is in the closed convex hull of
the candidate derivatives on the segment. The proof uses finite
evaluations, separation in a finite-dimensional space and compactness
of the closed convex hull in the complete Schwartz space.
-/
namespace FromAxioms.SchwartzSlope
open Filter Topology Set Metric
open BulkDistribution (Test Plane)
noncomputable section

def atPoint (x : Plane) : Test →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℝ Plane ℝ)

def slope (F : ℝ → Test) (a h : ℝ) := h⁻¹ • (F (a+h) - F a)

variable {F D : ℝ → Test}

theorem finite {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f d : ℝ → V} (b : ∀ s, HasDerivAt f (d s) s) (a : ℝ) {h : ℝ} (p : h ≠ 0)
    {S : Set V} (c : Convex ℝ S) (l : IsClosed S)
    (j : ∀ r ∈ Icc (0:ℝ) 1, d (a+r*h) ∈ S) :
    h⁻¹ • (f (a+h)-f a) ∈ S := by
  by_contra k
  obtain ⟨L,w,m,v⟩ := geometric_hahn_banach_closed_point c l k
  have dL (r : ℝ) : HasDerivAt (fun x => L (f (a+x*h))) (h * L (d (a+r*h))) r := by
    have i := (L.hasFDerivAt.comp_hasDerivAt _ (b (a+r*h))).scomp r
      (((hasDerivAt_id' r).mul_const h).const_add a)
    simpa only [one_mul,smul_eq_mul,Function.comp_def] using i
  obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun x _ => (dL x).continuousAt.continuousWithinAt) (fun x _ => dL x)
  simp only [one_mul,zero_mul,add_zero,sub_zero,div_one] at e
  rw [map_smul,map_sub,smul_eq_mul,← e,inv_mul_cancel_left₀ p] at v
  exact (m _ (j _ (Ioo_subset_Icc_self hr))).not_ge v.le

theorem membership (d : Continuous D)
    (b : ∀ x s, HasDerivAt (fun t => F t x) (D s x) s)
    (a : ℝ) {h : ℝ} (p : h ≠ 0) {S : Set Test} (c : Convex ℝ S) (l : IsClosed S)
    (j : ∀ r ∈ Icc (0:ℝ) 1, D (a+r*h) ∈ S) : slope F a h ∈ S := by
  have : CompleteSpace Test := SchwartzComplete.complete
  let T := (fun r : ℝ => D (a+r*h)) '' Icc (0:ℝ) 1
  let U := closure (convexHull ℝ T)
  have k : IsCompact T := isCompact_Icc.image (by fun_prop)
  have m : IsCompact U := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(totallyBounded_convexHull.mpr k.totallyBounded).closure,isClosed_closure.isComplete⟩
  have v : Convex ℝ U := (convex_convexHull ℝ T).closure
  have g : U ⊆ S := closure_minimal (convexHull_min (image_subset_iff.mpr j) c) l
  let R (x : Plane) := {f : Test | atPoint x f = atPoint x (slope F a h)}
  have z : (U ∩ ⋂ x, R x).Nonempty := by
    refine m.inter_iInter_nonempty R (fun x => isClosed_eq (atPoint x).continuous continuous_const)
      (fun s => ?_)
    let P : Test →L[ℝ] (↥s → ℝ) := ContinuousLinearMap.pi fun x => atPoint x.val
    have e (t : ℝ) : HasDerivAt (fun u => P (F u)) (P (D t)) t :=
      hasDerivAt_pi.mpr fun x => b x.val t
    have r : P (slope F a h) ∈ P '' U := by
      rw [slope,map_smul,map_sub]
      refine finite e a p (v.linear_image P.toLinearMap) (m.image P.continuous).isClosed
        (fun t ht => mem_image_of_mem P ?_)
      exact subset_closure (subset_convexHull ℝ T (mem_image_of_mem _ ht))
    obtain ⟨f,hf,hf'⟩ := r
    exact ⟨f,hf,mem_iInter₂.mpr fun x hx => congrFun hf' ⟨x,hx⟩⟩
  obtain ⟨f,hf,u⟩ := z
  have e : f = slope F a h := SchwartzMap.ext fun x => mem_iInter.mp u x
  exact e ▸ g hf

theorem tendsto (d : Continuous D)
    (b : ∀ x s, HasDerivAt (fun t => F t x) (D s x) s) (a : ℝ) :
    Tendsto (slope F a) (𝓝[≠] 0) (𝓝 (D a)) := by
  rw [(schwartz_withSeminorms ℝ Plane ℝ).tendsto_nhds]
  intro i ε pe
  let q := schwartzSeminormFamily ℝ Plane ℝ i
  have l : Continuous q := (schwartz_withSeminorms ℝ Plane ℝ).continuous_seminorm i
  have e : Tendsto (fun t => q (D t-D a)) (𝓝 a) (𝓝 0) := by
    simpa [Function.comp_def] using (l.tendsto (D a-D a)).comp ((d.tendsto a).sub_const (D a))
  obtain ⟨δ,p,u⟩ := Metric.mem_nhds_iff.mp (e.eventually_lt_const (half_pos pe))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) p)]
    with h hh eh
  refine lt_of_le_of_lt (show slope F a h ∈ q.closedBall (D a) (ε/2) from
    membership d b a hh (q.convex_closedBall _ _)
      (isClosed_le (l.comp (continuous_id.sub continuous_const)) continuous_const) ?_)
    (half_lt_self pe)
  intro r hr
  change q (D (a+r*h)-D a) ≤ ε/2
  apply le_of_lt
  apply u
  rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_nonneg hr.1]
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at eh
  exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans_lt eh

end
end FromAxioms.SchwartzSlope
