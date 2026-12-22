import math.OrderBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# A multilinear kernel up to the real boundary of the central gap

Linearity in the profiles and holomorphy in the parallel time direction
pass to the closed central gap by continuity. Use absolute value to
extend the auxiliary real parameter across zero.
-/
namespace Theory.OrderCut
open Function Filter Topology Complex Set
open SectionDecay (Profiles Times)
open SectionTransport (Operator)
open TimePlane (place)

noncomputable section
variable (c : OrderCut) {t y δ : ℝ}

theorem close {f g : ℝ → ℂ} (a : Continuous f) (b : Continuous g)
    (e : ∀ x, 0 < x → f x = g x) (h : 0 ≤ δ) : f δ = g δ := by
  rcases h.eq_or_lt with p|p
  · subst δ
    refine tendsto_nhds_unique_of_eventuallyEq
      (a.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      (b.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using e x hx
  exact e _ p

theorem hol_limit {f : ℝ → ℂ → ℂ} {U : Set ℂ} (o : IsOpen U)
    (a : ∀ z ∈ U, ContinuousAt (uncurry f) (0,z))
    (b : ∀ δ, 0 < δ → DifferentiableOn ℂ (f δ) U) :
    DifferentiableOn ℂ (f 0) U := by
  have t : TendstoLocallyUniformlyOn f (f 0) (𝓝[>] (0:ℝ)) U := by
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε p z hz => ?_
    have e : ∀ᶠ x : ℝ × ℂ in 𝓝 (0,z), dist (f 0 x.2) (f x.1 x.2) < ε := by
      have h := a z hz
      have b : ContinuousAt (fun x : ℝ × ℂ => f 0 x.2) (0,z) :=
        h.comp (x := (0,z)) (f := fun x : ℝ × ℂ => (0,x.2))
          (continuousAt_const.prodMk continuousAt_snd)
      exact (b.tendsto.dist h.tendsto).eventually_lt_const
        (by simpa only [uncurry,dist_self] using p)
    rw [Filter.Eventually,nhds_prod_eq] at e
    obtain ⟨S,s,T,u,w⟩ := mem_prod_iff.mp e
    exact ⟨T,mem_nhdsWithin_of_mem_nhds u,
      eventually_of_mem (mem_nhdsWithin_of_mem_nhds s) fun δ r x q => @w (δ,x) ⟨r,q⟩⟩
  exact t.differentiableOn (eventually_of_mem self_mem_nhdsWithin b) o

end
end Theory.OrderCut
