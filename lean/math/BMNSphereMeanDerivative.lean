import math.BMNSphereAverage
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A derivative under the average around the string
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open Real Set Filter MeasureTheory Metric Topology
open scoped Interval

/-- Only local regularity near the line z = 0 is required. Compactness
gives a common neighborhood for the entire spatial integral. -/
theorem mean_deriv {F : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ σ, ContDiffAt ℝ 1 F (0,σ))
    (d : ∀ σ, HasDerivAt (fun z => F (z,σ)) (f σ) 0) :
    HasDerivAt (fun z => mean (fun σ => F (z,σ))) (mean f) 0 := by
  let U := {p | ContDiffAt ℝ 1 F p}
  have o : IsOpen U := isOpen_iff_mem_nhds.mpr
    (fun x hx => (show ContDiffAt ℝ 1 F x from hx).eventually (by simp))
  have sub : {(0:ℝ)} ×ˢ uIcc (-π) π ⊆ U := by
    rintro ⟨z,t⟩ ⟨hz,_⟩
    change z = 0 at hz
    subst z
    exact h t
  have k := isCompact_uIcc (a := -π) (b := π)
  obtain ⟨V,W,hv,_,hz,hw,e⟩ := generalized_tube_lemma isCompact_singleton k o sub
  obtain ⟨r,hr,hrV⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hz rfl))
  have regular (p : ℝ × ℝ) (hp : p ∈ closedBall 0 r ×ˢ uIcc (-π) π) :
      ContDiffAt ℝ 1 F p := e ⟨hrV hp.1,hw hp.2⟩
  let D (z t : ℝ) := fderiv ℝ F (z,t) (1,0)
  have cd : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (closedBall 0 r ×ˢ uIcc (-π) π) :=
    fun p hp => (((regular p hp).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℝ) r).prod k).exists_bound_of_continuousOn cd
  have cont (z : ℝ) (s : z ∈ closedBall 0 r) :
      ContinuousOn (fun t => F (z,t)) (uIcc (-π) π) :=
    fun t ht => ((regular (z,t) ⟨s,ht⟩).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have diff (t z : ℝ) (a : ContDiffAt ℝ 1 F (z,t)) :
      HasDerivAt (fun y => F (y,t)) (D z t) z :=
    (a.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_id' z).prodMk (hasDerivAt_const z t))
  have v : Continuous (D 0) := continuous_iff_continuousAt.mpr fun t =>
    (((h t).continuousAt_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id).continuousAt).clm_apply continuousAt_const
  have m := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => F (z,t)) (F' := D) (bound := fun _ => C) (μ := volume)
    (closedBall_mem_nhds (0:ℝ) hr)
    ((eventually_mem_nhds_iff.mpr (closedBall_mem_nhds _ hr)).mono fun z s =>
      ((cont z (mem_of_mem_nhds s)).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((cont 0 (mem_closedBall_self hr.le)).intervalIntegrable)
    v.aestronglyMeasurable
    (ae_of_all _ fun t ht z s => hC (z,t) ⟨s,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t ht z s => diff t z (regular (z,t) ⟨s,uIoc_subset_uIcc ht⟩))
  have eq : f = D 0 := funext fun t => (d t).unique (diff t 0 (h t))
  rw [eq]
  exact m.2.div_const _

end
end Theory.PlaneWave.Sphere
