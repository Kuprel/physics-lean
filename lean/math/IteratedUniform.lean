import Mathlib
import math.Irreducible

/-!
# Iterating approximations with a moving time

First take one limit with a joint time parameter, then take another.
Local compactness keeps the time neighbourhood independent of both
indices even when the second cutoff depends on the first.
-/
namespace Theory.IteratedUniform
noncomputable section
set_option autoImplicit false
open Set Filter Topology

variable {I J E X : Type} {l : Filter I} {r : Filter J}

theorem joint [TopologicalSpace E] [TopologicalSpace X] [LocallyCompactSpace X]
    {A : I → J → X → E} {B : I → X → E} {t : X} {v : E}
    (inner : ∀ i s, Tendsto (fun z : J × X => A i z.1 z.2) (r ×ˢ 𝓝 s) (𝓝 (B i s)))
    (outer : Tendsto (fun z : I × X => B z.1 z.2) (l ×ˢ 𝓝 t) (𝓝 v)) :
    Tendsto (fun z : (I × J) × X => A z.1.1 z.1.2 z.2) (l.curry r ×ˢ 𝓝 t) (𝓝 v) := by
  intro U hU
  obtain ⟨V,hV,o,vV⟩ := mem_nhds_iff.mp hU
  obtain ⟨p,hp,q,hq,b⟩ := eventually_prod_iff.mp (outer.eventually (o.mem_nhds vV))
  obtain ⟨K,hK,e,c⟩ := local_compact_nhds hq
  have a : ∀ᶠ z : I × J in l.curry r, ∀ s ∈ K, A z.1 z.2 s ∈ V := by
    rw [eventually_curry_iff]
    filter_upwards [hp] with i hi
    have f : ∀ᶠ z : J × X in r ×ˢ 𝓝ˢ K, A i z.1 z.2 ∈ V := by
      apply c.mem_prod_nhdsSet_of_forall
      exact fun s hs => (inner i s).eventually (o.mem_nhds (b hi (e hs)))
    exact f.curry.mono fun _ u => u.self_of_nhdsSet
  change ∀ᶠ z : (I × J) × X in l.curry r ×ˢ 𝓝 t, A z.1.1 z.1.2 z.2 ∈ U
  filter_upwards [tendsto_fst.eventually a,tendsto_snd.eventually hK] with z hz hs
  exact hV (hz z.2 hs)

theorem uniform [MetricSpace E] [r.NeBot]
    {A : I → J → X → E} {B : I → X → E} {f : X → E} {S : Set X}
    (a : TendstoUniformlyOn (fun z : I × J => A z.1 z.2) f (l.curry r) S)
    (b : ∀ i x, Tendsto (fun j => A i j x) r (𝓝 (B i x))) :
    TendstoUniformlyOn B f l S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  have k := eventually_curry_iff.mp (Metric.tendstoUniformlyOn_iff.mp a _ (half_pos e))
  filter_upwards [k] with i hi
  intro x hx
  exact lt_of_le_of_lt (le_of_tendsto (tendsto_const_nhds.dist (b i x))
    (hi.mono fun _ hj => (hj x hx).le)) (half_lt_self e)

end
end Theory.IteratedUniform
