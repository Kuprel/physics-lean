import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Varying a constant configuration on a finite time interval

The Lagrangian need only be continuously differentiable near the
chosen point. This accommodates square-root actions that lose
differentiability at the speed limit.
-/
namespace Theory.LocalVariation
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Metric Topology
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E}
    {L : E → ℝ} {f : ℝ → E}

theorem integral (hc : Continuous L) (hl : ContDiffAt ℝ 1 L y)
    (hf : Continuous f) (a b : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ t in a..b, L (y+s • f t))
      (∫ t in a..b, fderiv ℝ L y (f t)) 0 := by
  let X : ℝ × ℝ → E := fun p => y + p.1 • f p.2
  have hx : Continuous X := continuous_const.add (continuous_fst.smul (hf.comp continuous_snd))
  have k := isCompact_uIcc (a := a) (b := b)
  obtain ⟨U,hu,ho,hy⟩ := _root_.mem_nhds_iff.mp (hl.eventually (by simp))
  have sub : {(0:ℝ)} ×ˢ uIcc a b ⊆ X ⁻¹' U := by
    rintro ⟨s,t⟩ ⟨hs,_⟩
    simp only [mem_singleton_iff] at hs
    simpa [X,hs] using hy
  obtain ⟨V,W,hv,_,hz,hw,h⟩ := generalized_tube_lemma isCompact_singleton k (ho.preimage hx) sub
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hz rfl))
  let D (s t : ℝ) := fderiv ℝ L (X (s,t)) (f t)
  have smooth (p : ℝ × ℝ) (hp : p ∈ closedBall 0 r ×ˢ uIcc a b) :
      ContDiffAt ℝ 1 L (X p) := hu (h ⟨hs hp.1,hw hp.2⟩)
  have hd : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (closedBall 0 r ×ˢ uIcc a b) := by
    intro p hp
    exact ((((smooth p hp).continuousAt_fderiv one_ne_zero).comp hx.continuousAt).clm_apply
      (hf.comp continuous_snd).continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℝ) r).prod k).exists_bound_of_continuousOn hd
  have c (s : ℝ) : Continuous (fun t => L (y+s • f t)) :=
    hc.comp (continuous_const.add (hf.const_smul _))
  have d : Continuous (D 0) := by
    have q : D 0 = fun t => fderiv ℝ L y (f t) := by ext t; simp [D,X]
    rw [q]
    exact (fderiv ℝ L y).continuous.comp hf
  have deriv (t : ℝ) (ht : t ∈ Ι a b) (s : ℝ) (hd : s ∈ closedBall 0 r) :
      HasDerivAt (fun z : ℝ => L (y+z • f t)) (D s t) s := by
    have i : HasDerivAt (fun u : ℝ => y + u • f t) (f t) s := by
      simpa using! (((hasDerivAt_id' s).smul_const (f t)).const_add y)
    exact ((smooth (s,t) ⟨hd,uIoc_subset_uIcc ht⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s i
  have z := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => L (y+s • f t)) (F' := D) (bound := fun _ => M)
    (closedBall_mem_nhds (0:ℝ) hr) (Eventually.of_forall fun s => (c s).aestronglyMeasurable)
    ((c 0).intervalIntegrable (μ := volume) a b) d.aestronglyMeasurable
    (ae_of_all _ fun t ht s h' => hM (s,t) ⟨h',uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (ae_of_all _ deriv)
  simpa only [D,X,zero_smul,add_zero] using! z.2

end
end Theory.LocalVariation
