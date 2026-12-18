import math.SpectralGrid

/-!
# Finite sums of translations on the physical Hilbert space
-/
namespace Theory.Ruelle
open MeasureTheory Filter SpectralCharacters Set
open scoped Topology InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (W : World H)

def packetSum (s : Finset Event) (v : Event → H) (L : StrongDual ℝ Event) :=
  ∑ p ∈ s, e L p • v p

theorem continuous_character (p : Event) : Continuous (fun a => e (W.frame (-a)) p) := by
  have hc := W.frame.toLinearMap.continuous_of_finiteDimensional
  change Continuous W.frame at hc
  unfold e
  fun_prop

theorem continuous_packetSum (s : Finset Event) (v : Event → H) :
    Continuous (fun a => packetSum s v (W.frame (-a))) := by
  exact continuous_finsetSum _ fun p _ => (continuous_character W p).smul continuous_const

/-- All sampled frequencies lie in the support of the original state,
including when that support is unbounded. -/
structure Sampling (W : World H) (x : H) where
  cells : ℕ → Finset Event
  value : ℕ → Event → H
  support : ∀ n p, p ∈ cells n → p ∈ W.spec x
  norm : ∀ n L, ‖packetSum (cells n) (value n) L‖ = ‖x‖
  limit : ∀ L, Tendsto (fun n => packetSum (cells n) (value n) L) atTop (𝓝 (W.D.T L x))

theorem sampling [CompleteSpace H] (x : H) : Nonempty (Sampling W x) := by
  classical
  by_cases hx : x = 0
  · subst x
    exact ⟨⟨fun _ => ∅, fun _ _ => 0, by simp, by simp [packetSum], by simp [packetSum]⟩⟩
  obtain ⟨p,hp⟩ := W.support_ne hx
  obtain ⟨F,hF,_⟩ := W.D.cyclic x
  let g := SimpleFunc.approxOn id measurable_id (W.spec x) p hp
  let z := fun n q => F (Grid.cell (W.D.μ x) (g n) q)
  have h (n : ℕ) (L : StrongDual ℝ Event) :
      packetSum (g n).range (z n) L = F (Grid.sample (W.D.μ x) (g n) L) := by
    simp [Grid.sample, packetSum, z]
  refine ⟨⟨fun n => (g n).range, z, ?_, ?_, ?_⟩⟩
  · intro n
    exact SimpleFunc.forall_mem_range.mpr (fun q => SimpleFunc.approxOn_mem _ hp n q)
  · intro n L
    rw [h, F.norm_map, Grid.sample_norm, ← F.norm_map, hF, LinearIsometryEquiv.norm_map]
  · intro L
    have ha : ∀ᵐ q ∂W.D.μ x, Tendsto (fun n => g n q) atTop (𝓝 q) := by
      filter_upwards [Measure.support_mem_ae (μ := W.D.μ x)] with q hq
      exact SimpleFunc.tendsto_approxOn measurable_id hp (subset_closure hq)
    simp_rw [h]
    rw [← hF]
    exact F.continuous.continuousAt.tendsto.comp (Grid.approx g ha L)

end
end Theory.Ruelle
