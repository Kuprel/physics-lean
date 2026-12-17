import FromAxioms.SchwartzSlope
import Mathlib.Data.Finset.Piecewise

/-!
# Product rule for Schwartz multilinear distributions

A finite telescoping argument differentiates one slot at a time.
This uses only the locally convex topology on the test space.
-/
namespace FromAxioms.SchwartzVariation
open Function Filter Topology Finset
open BulkDistribution (Test)
noncomputable section

variable {ι E : Type} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ContinuousMultilinearMap ℝ (fun _ : ι => Test) E)
    {F : ℝ → ι → Test} {D : ι → Test} {a : ℝ}

theorem partial_rule (s : Finset ι) (c : Continuous F)
    (d : ∀ i, Tendsto (SchwartzSlope.slope (fun t => F t i) a) (𝓝[≠] 0) (𝓝 (D i))) :
    HasDerivAt (fun t => M (s.piecewise (F t) (F a)))
      (∑ i ∈ s, M (update (F a) i (D i))) a := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const a (M (F a))
  | @insert i s hi ih =>
    let G (t : ℝ) := s.piecewise (F t) (F a)
    have j (t : ℝ) : G t i = F a i := by simp [G,hi]
    have ga : G a = F a := by ext k : 1; simp [G,piecewise]
    have h : Continuous G := by
      refine continuous_pi fun k => ?_
      by_cases p : k ∈ s
      · simpa only [G,piecewise,if_pos p,Function.comp_def] using (continuous_apply k).comp c
      simp only [G,piecewise,if_neg p]
      exact continuous_const
    have u : Tendsto (fun x : ℝ => G (a+x)) (𝓝[≠] 0) (𝓝 (F a)) := by
      simpa only [Function.comp_def,Pi.add_apply,id_eq,add_zero,ga] using (h.comp
        (continuous_const.add continuous_id : Continuous (fun x : ℝ => a+x))).continuousAt.tendsto
          (x := (0:ℝ)) |>.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have r : Tendsto (fun x : ℝ => update (G (a+x)) i (SchwartzSlope.slope (fun t => F t i) a x))
        (𝓝[≠] 0) (𝓝 (update (F a) i (D i))) := by
      refine tendsto_pi_nhds.mpr fun k => ?_
      by_cases p : k = i
      · subst k
        simpa only [update_self] using d i
      simpa only [update_of_ne p] using tendsto_pi_nhds.mp u k
    have e : HasDerivAt (fun t => M (update (G t) i (F t i)) - M (G t))
        (M (update (F a) i (D i))) a := by
      apply hasDerivAt_iff_tendsto_slope_zero.mpr
      apply (((map_continuous M).tendsto _).comp r).congr
      intro x
      have w : update (G (a+x)) i (F a i) = G (a+x) := by
        rw [← j (a+x),update_eq_self]
      simp only [Function.comp_def,SchwartzSlope.slope,ContinuousMultilinearMap.map_update_smul,
        ContinuousMultilinearMap.map_update_sub,w,ga,update_eq_self,sub_self,sub_zero]
    rw [sum_insert hi]
    simpa only [piecewise_insert,G,sub_add_cancel] using e.fun_add ih

theorem rule [Fintype ι] (c : Continuous F)
    (d : ∀ i, Tendsto (SchwartzSlope.slope (fun t => F t i) a) (𝓝[≠] 0) (𝓝 (D i))) :
    HasDerivAt (fun t => M (F t)) (∑ i, M (update (F a) i (D i))) a := by
  simpa using partial_rule M univ c d

end
end FromAxioms.SchwartzVariation
