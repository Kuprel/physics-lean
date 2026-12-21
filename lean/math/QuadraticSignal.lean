import math.QuadraticRegions

/-!
# The vacuum functional for compactly supported continuum currents

Each side uses its own Hilbert-space solution. No limit of a
chosen discretization occurs in the definition of the observable.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies MeasureTheory Filter Topology
open PacketFamily (Act Stationary)
open scoped InnerProductSpace

variable {H I K E Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {t : ℂ} {x : I → H} {α : Act I} {f : Prep I → K} {g : Prep I → E}
  (m : Model t x f) (n : Model t x g) (h : Stationary α x)
  (μ : Measure Y) [IsProbabilityMeasure μ] (J : Profile x Y)

def Model.continuumScatter : K ≃ₗᵢ[ℂ] K :=
  let R := J.compact.choose
  m.distributed (J.interaction h) μ (-R) R

theorem Model.continuumWindow {R : ℝ} (a : J.covers R) (w : K) :
    m.continuumScatter h μ J w = m.distributed (J.interaction h) μ (-R) R w := by
  have c : J.covers J.compact.choose := J.compact.choose_spec.2
  rcases le_total J.compact.choose R with e|e
  · exact (m.fixed_window h μ J c e w).symm
  exact m.fixed_window h μ J a e w

theorem Model.continuumRemote (w : K) :
    Tendsto (fun R : ℝ => m.distributed (J.interaction h) μ (-R) R w)
      atTop (𝓝 (m.continuumScatter h μ J w)) := by
  obtain ⟨R,_,a⟩ := J.compact
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop R).mono
    fun _ b => m.continuumWindow h μ J (fun r e => a r (b.trans e)) w)

def Model.continuumResponse := ⟪f vac,m.continuumScatter h μ J (f vac)⟫_ℂ

theorem Model.continuumZero (a : ⟪f vac,f vac⟫_ℂ = 1) (z : J.current = 0) :
    m.continuumResponse h μ J = 1 := by
  have c : J.covers 0 := fun r _ y => congrFun (congrFun z r) y
  have q : m.distributed (J.interaction h) μ 0 0 (f vac) = f vac :=
    (m.complete_law _ _).initial _ _
  rw [Model.continuumResponse,m.continuumWindow h μ J c,neg_zero,q,a]

theorem Model.scattering_transform {T : K ≃ₗᵢ[ℂ] E} (e : ∀ p, T (f p) = g p) (w : K) :
    T (m.continuumScatter h μ J w) = n.continuumScatter h μ J (T w) :=
  m.distributed_transport n _ μ e _ _ _

theorem Model.same_signal {T : K ≃ₗᵢ[ℂ] E} (e : ∀ p, T (f p) = g p) :
    m.continuumResponse h μ J = n.continuumResponse h μ J := by
  rw [Model.continuumResponse,Model.continuumResponse,← T.inner_map_map,
    m.scattering_transform n h μ J e,e]

theorem Model.sample_signal {R : ℕ → SimpleFunc Y Y}
    (a : ∀ᵐ y ∂μ, Tendsto (fun i => R i y) atTop (𝓝 y))
    {S : ℝ} (b : J.covers S) :
    Tendsto (fun i => ⟪f vac,m.propagator ((J.interaction h).sample μ (R i)) (-S) S (f vac)⟫_ℂ)
      atTop (𝓝 (m.continuumResponse h μ J)) := by
  rw [Model.continuumResponse,m.continuumWindow h μ J b]
  exact tendsto_const_nhds.inner (m.refine (J.interaction h) μ a _ _ _)

end
end Theory.QuadraticWords
