import FromAxioms.NullTube
import FromAxioms.RegularHorizon
import FromAxioms.PenroseSplitting

/-!
# Area gain and Penrose focusing from null rays with no timelike shortcut

The geometric inputs are adapted local coordinates, the screen equations
and achronality. The index inequality follows from the metric in these
coordinates. For Penrose focusing the chart need only be supplied for
segments ending on the boundary of the future of the source.
-/
namespace FromAxioms.HorizonCuts
open Set MeasureTheory
noncomputable section

structure AchronalGenerator (R : NormalRay) : Prop where
  data : ∀ t, 0 ≤ t → R.RegularData t
  chart : ∀ L, 0 ≤ L → ∃ T : Tube R.K L, ¬ T.Shortcut (R.V 0)
  convergence : ∀ t, 0 ≤ t → 0 ≤ (R.K t).trace

theorem AchronalGenerator.regular {R : NormalRay} (h : AchronalGenerator R) : FutureRegular R := by
  refine ⟨h.data,?_,h.convergence⟩
  intro L hL
  obtain ⟨T,ht⟩ := h.chart L hL
  exact T.index (fun t ht' => (h.data t ht'.1).cont.continuousWithinAt) ht

theorem horizon_area {X : Type*} [MeasurableSpace X] (μ : Measure X) (R : X → NormalRay)
    (born a b : X → ℝ) (u v : X → Transverse) (ho : ∀ x, a x ≤ b x)
    (reg : ∀ x ∈ labels born a, AchronalGenerator (R x))
    (hm : MeasurableSet (labels born a))
    (hi : IntegrableOn (jacobian R born a u) (labels born a) μ)
    (hj : IntegrableOn (jacobian R born b v) (labels born b) μ) :
    (∫ x in labels born a, jacobian R born a u x ∂μ) +
      (∫ x in labels born b \ labels born a, jacobian R born b v x ∂μ) ≤
      ∫ x in labels born b, jacobian R born b v x ∂μ :=
  area_gain μ R born a b u v ho (fun x hx => (reg x hx).regular) hm hi hj
end
end FromAxioms.HorizonCuts

namespace FromAxioms.CauchyFront
open Set HorizonCuts

/-- A normal ray to each boundary point and the local meaning of
timelike curves in a chart suffice. No lower bound on the index is assumed. -/
theorem penrose_of_charts {X P : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (C : Causality X) (S : P → Event X) (hs : Continuous S)
    (noncompact : ¬ IsCompact (univ : Set X))
    (domain : Set (P × ℝ)) (ray : P × ℝ → Event X) (R : P → NormalRay)
    (cont : ContinuousOn ray domain)
    (reg : ∀ p t, (p,t) ∈ domain → (R p).RegularData t)
    (ric : ∀ p t, (p,t) ∈ domain → 0 ≤ ((R p).K t).trace)
    (trapped : ∀ p, ((R p).V 0).trace < 0)
    (hc : Continuous fun p => ((R p).V 0).trace)
    (normal : ∀ q ∈ C.front S, ∃ p t, 0 ≤ t ∧ ray (p,t) = q ∧
      ∃ T : Tube (R p).K t, T.Shortcut ((R p).V 0) → q ∈ C.future S) :
    ∃ p t, 0 ≤ t ∧ (p,t) ∉ domain := by
  by_contra! all
  have h := penrose C S hs noncompact domain ray R cont reg ric trapped hc (by
    intro q hq
    by_cases hf : q ∈ C.future S
    · exact Or.inl hf
    obtain ⟨p,t,ht,he,T,hr⟩ := normal q ⟨hq,hf⟩
    exact Or.inr ⟨p,t,ht,he,T.index (fun s hs' =>
      (reg p s (all p s hs'.1)).cont.continuousWithinAt) (fun h => hf (hr h))⟩)
  obtain ⟨p,t,ht,he⟩ := h
  exact he (all p t ht)
end FromAxioms.CauchyFront
