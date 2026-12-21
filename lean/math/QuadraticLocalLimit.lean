import math.QuadraticAverages
import math.QuadraticSignal
import math.GalerkinIteration

/-!
# Recovering discrete pulse scattering from continuous densities

The limit is strong on every vector and uniform over compact families
of times and vectors. Only the spatial weights shrink here. There is
no frequency cutoff and the time profiles need not be disjoint.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies WordOperators PacketLocalization MeasureTheory Filter Topology Set
open PacketFamily (Act Stationary)
open scoped InnerProductSpace

variable {H I K Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {t : ℂ} {x : I → H} {α : Act I} {f : Prep I → K}
  (m : Model t x f) (h : Stationary α x) (J : Pulse I) {L : Y → Fin 2 → I}
  (c : ∀ i, Continuous fun y => x (L y i))
  {a : Fin J.n → Y} (e : ∀ j, L (a j) = J.legs j)
  {μ : Measure Y} [IsProbabilityMeasure μ] (w : ∀ j, Weights μ (a j))

omit [CompleteSpace H] in
theorem Model.distributed_limit (F : ℕ → Density x Y) (μ : Measure Y) [IsProbabilityMeasure μ]
    {Λ : Type} [Fintype Λ] (P : Path x Λ)
    (a : ∀ s v, Tendsto (fun z : ℕ × ℝ => m.integrated (F z.1) μ z.2 v)
      (atTop ×ˢ 𝓝 s) (𝓝 (m.test P s v).val))
    {C : Set (ℝ × ℝ × K)} (k : IsCompact C) :
    TendstoUniformlyOn (fun n z => m.distributed (F n) μ z.1 z.2.1 z.2.2)
      (fun z => m.propagator P z.1 z.2.1 z.2.2) atTop C := by
  obtain ⟨R,d⟩ := PacketQuadrature.refinements μ
  have u := (m.system P).completed.iterated_windows
    (A := fun n j => m.test ((F n).sample μ (R j))) (B := fun n => m.integrated (F n) μ)
    (r := atTop) (l := atTop)
    (fun n => m.complete_law (F n) μ)
    (fun n => m.sampling (F n) μ (R := R) (Eventually.of_forall d))
    (fun n j => m.system ((F n).sample μ (R j))) a k
  exact u

include e

theorem Model.localized_windows {C : Set (ℝ × ℝ × K)} (k : IsCompact C) :
    TendstoUniformlyOn (fun n z =>
      m.distributed ((J.localized c w n).interaction h) μ z.1 z.2.1 z.2.2)
      (fun z => m.propagator (J.path h) z.1 z.2.1 z.2.2) atTop C :=
  m.distributed_limit (fun n => (J.localized c w n).interaction h) μ (J.path h)
    (m.localized_tests h J c e w) k

theorem Model.localized_scatter (v : K) :
    Tendsto (fun n => m.continuumScatter h μ (J.localized c w n) v)
      atTop (𝓝 (m.scatter h J v)) := by
  obtain ⟨R,_,b⟩ := CompactDrive.covered J.profile
  rw [m.at_radius h J b]
  refine ((m.localized_windows h J c e w (isCompact_singleton (x := (-R,R,v)))).tendsto_at
    (mem_singleton _)).congr ?_
  exact fun n => (m.continuumWindow h μ _ (J.localized_covers c w b n) v).symm

theorem Model.localized_response :
    Tendsto (fun n => m.continuumResponse h μ (J.localized c w n))
      atTop (𝓝 (m.response h J)) :=
  tendsto_const_nhds.inner (𝕜 := ℂ) (m.localized_scatter h J c e w (f vac))

end
end Theory.QuadraticWords
