import math.QuadraticProfiles
import math.QuadraticScattering

/-!
# Free rotation and the support of an integrated current

Conjugation by the free flow commutes with the integral, including
the terms in the word action that reconnect two different pairs.
Outside the time support the evolution is exactly the identity.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies WordOperators Galerkin MeasureTheory Filter Topology Set
open PacketFamily (Act Stationary)
open scoped InnerProductSpace Interval

variable {H I K Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {t : ℂ} {x : I → H} {α : Act I} {f : Prep I → K} (m : Model t x f)
  [CompleteSpace H] (h : Stationary α x) (μ : Measure Y) (J : Profile x Y)

theorem Model.interaction_identity {L : Stone.Flow K}
    (v : ∀ s p, L.U s (f p) = f ((time α).change s p)) (s : ℝ) (p : Prep I) :
    L.U (-s) (m.integrated J.static μ s (input f ((time α).change s p))) =
      m.integrated (J.interaction h) μ s (input f p) := by
  unfold Model.integrated
  change (L.U (-s)).toLinearIsometry _ = _
  rw [← LinearIsometry.integral_comp_comm]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change L.U (-s) _ = (m.point (J.interaction h) s y (input f p)).val
  rw [m.point_word,m.point_word,map_smul,map_add,map_smul,map_smul,
    turn_create v,turn_remove v h,← (time α).add,neg_add_cancel,(time α).zero]
  rfl

variable [BorelSpace Y] [IsProbabilityMeasure μ]

omit [CompleteSpace H] in
theorem Model.inactive (F : Density x Y) {s u : ℝ}
    (b : ∀ r ∈ [[s,u]], ∀ y, F.amplitude r y = 0) (w : K) :
    m.distributed F μ s u w = w := by
  obtain ⟨R,a⟩ := PacketQuadrature.refinements μ
  refine tendsto_nhds_unique (m.refine F μ (R := R) (Eventually.of_forall a) s u w) ?_
  refine tendsto_const_nhds.congr fun i => Eq.symm (m.still _ ?_ _)
  intro r e p
  have z : (F.sample μ (R i)).amplitude r = 0 := by
    funext j
    simp [Density.sample,b r e]
  rw [z,dead]

theorem Model.fixed_window {R S : ℝ} (c : J.covers R) (l : R ≤ S) (w : K) :
    m.distributed (J.interaction h) μ (-S) S w =
      m.distributed (J.interaction h) μ (-R) R w := by
  have a : m.distributed (J.interaction h) μ (-S) (-R) w = w := by
    apply m.inactive
    rw [uIcc_of_le (neg_le_neg l)]
    exact fun r e => c r ((le_neg.mp e.2).trans (neg_le_abs _))
  have b (y : K) : m.distributed (J.interaction h) μ R S y = y := by
    apply m.inactive
    rw [uIcc_of_le l]
    exact fun r e => c r (e.1.trans (le_abs_self _))
  let p := m.complete_law (J.interaction h) μ
  change p.evolve (-S) S w = p.evolve (-R) R w
  rw [← p.composable (-S) (-R),show p.evolve (-S) (-R) w = w from a,
    ← p.composable (-R) R,show ∀ x, p.evolve R S x = x from b]

end
end Theory.QuadraticWords
