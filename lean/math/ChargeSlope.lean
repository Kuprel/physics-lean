import math.SchwartzSlope
import math.SchwartzMoves

/-!
# Differentiating complex-valued Schwartz tests in any dimension

Extend the real test argument of SchwartzSlope to complex evaluations,
viewing each finite set of values as a real normed vector space.
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

open Metric SchwartzMap
open scoped SchwartzMap ContDiff
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def atPoint (x : X) : 𝓢(X,ℂ) →L[ℝ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℝ X ℂ)

def slope (F : ℝ → 𝓢(X,ℂ)) (a h : ℝ) := h⁻¹ • (F (a+h) - F a)

variable {F D : ℝ → 𝓢(X,ℂ)}

theorem membership (d : Continuous D)
    (b : ∀ x s, HasDerivAt (fun t => F t x) (D s x) s)
    (a : ℝ) {h : ℝ} (p : h ≠ 0) {S : Set 𝓢(X,ℂ)} (c : Convex ℝ S) (l : IsClosed S)
    (j : ∀ r ∈ Icc (0:ℝ) 1, D (a+r*h) ∈ S) : slope F a h ∈ S := by
  have : CompleteSpace 𝓢(X,ℂ) := SchwartzComplete.complete
  let T := (fun r : ℝ => D (a+r*h)) '' Icc (0:ℝ) 1
  let U := closure (convexHull ℝ T)
  have k : IsCompact T := isCompact_Icc.image (by fun_prop)
  have m : IsCompact U := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(totallyBounded_convexHull.mpr k.totallyBounded).closure,isClosed_closure.isComplete⟩
  have v : Convex ℝ U := (convex_convexHull ℝ T).closure
  have g : U ⊆ S := closure_minimal (convexHull_min (image_subset_iff.mpr j) c) l
  let R (x : X) := {f : 𝓢(X,ℂ) | atPoint x f = atPoint x (slope F a h)}
  have z : (U ∩ ⋂ x, R x).Nonempty := by
    refine m.inter_iInter_nonempty R (fun x => isClosed_eq (atPoint x).continuous continuous_const)
      (fun s => ?_)
    let P : 𝓢(X,ℂ) →L[ℝ] (↥s → ℂ) := ContinuousLinearMap.pi fun x => atPoint x.val
    have e (t : ℝ) : HasDerivAt (fun u => P (F u)) (P (D t)) t :=
      hasDerivAt_pi.mpr fun x => b x.val t
    have r : P (slope F a h) ∈ P '' U := by
      rw [slope,map_smul,map_sub]
      refine SchwartzSlope.finite e a p (v.linear_image P.toLinearMap) (m.image P.continuous).isClosed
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
  rw [(schwartz_withSeminorms ℝ X ℂ).tendsto_nhds]
  intro i ε pe
  let q := schwartzSeminormFamily ℝ X ℂ i
  have l : Continuous q := (schwartz_withSeminorms ℝ X ℂ).continuous_seminorm i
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
end Theory.ChargeDecay
