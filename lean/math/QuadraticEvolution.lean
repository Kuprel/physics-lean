import math.QuadraticIntegral
import math.QuadraticTransport

/-!
# Evolution driven by a continuum of bilocal pairs

The exact equation has a unique bounded weak solution for each
initial state. Any refining positive rule converges to that solution
in norm. The same preparation isometry works for every distribution.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies WordOperators Galerkin MeasureTheory Filter Topology Set
open scoped InnerProductSpace

variable {H I K E Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {t : ℂ} {x : I → H} {f : Prep I → K} {g : Prep I → E}
  (m : Model t x f) (n : Model t x g)
  (F : Density x Y) (μ : Measure Y) [IsProbabilityMeasure μ]

theorem Model.complete_law : CompleteLaw (m.integrated F μ) := by
  obtain ⟨R,a⟩ := PacketQuadrature.refinements μ
  exact (m.sampling F μ (R := R) (Eventually.of_forall a)).complete
    (m.samples_mixed F μ R) (fun i => m.system (F.sample μ (R i)))

def Model.distributed (s u : ℝ) : K ≃ₗᵢ[ℂ] K := (m.complete_law F μ).evolve s u

theorem Model.well_posed (s : ℝ) (w : K) :
    ∃! ψ, ψ s = w ∧ Equation (m.integrated F μ) ψ ∧ Bounded ψ := by
  let q := m.complete_law F μ
  exact ⟨q.motion s w,⟨q.initial _ _,q.solves _ _,q.bounded _ _⟩,
    fun _ h => q.identify s h.2.1 h.2.2 h.1⟩

theorem Model.windows {R : ℕ → SimpleFunc Y Y}
    (a : ∀ᵐ y ∂μ, Tendsto (fun i => R i y) atTop (𝓝 y))
    {C : Set (ℝ × ℝ × K)} (k : IsCompact C) :
    TendstoUniformlyOn (fun i z => m.propagator (F.sample μ (R i)) z.1 z.2.1 z.2.2)
      (fun z => m.distributed F μ z.1 z.2.1 z.2.2) atTop C :=
  (m.complete_law F μ).compact_windows (m.sampling F μ a)
    (fun i => m.system (F.sample μ (R i))) k

theorem Model.refine {R : ℕ → SimpleFunc Y Y}
    (a : ∀ᵐ y ∂μ, Tendsto (fun i => R i y) atTop (𝓝 y))
    (s u : ℝ) (w : K) :
    Tendsto (fun i => m.propagator (F.sample μ (R i)) s u w)
      atTop (𝓝 (m.distributed F μ s u w)) :=
  (m.windows F μ a (isCompact_singleton (x := (s,u,w)))).tendsto_at (mem_singleton _)

theorem Model.distributed_transport {T : K ≃ₗᵢ[ℂ] E} (e : ∀ p, T (f p) = g p)
    (s u : ℝ) (w : K) :
    T (m.distributed F μ s u w) = n.distributed F μ s u (T w) := by
  obtain ⟨R,a⟩ := PacketQuadrature.refinements μ
  have h := ((T.continuous.tendsto _).comp
    (m.refine F μ (R := R) (Eventually.of_forall a) s u w))
  simp only [Function.comp_def,m.transport n _ e] at h
  exact tendsto_nhds_unique h (n.refine F μ (R := R) (Eventually.of_forall a) s u (T w))

end
end Theory.QuadraticWords
