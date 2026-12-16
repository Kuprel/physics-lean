import FromAxioms.GraphEnvelope
import FromAxioms.BoundedCutApproximation

/-!
# Simultaneous relative entropy recovery on nested cuts

For any unit vector of finite relative entropy at l we construct a
sequence from the complementary algebra at l. It converges in norm,
and the entropies converge at every t ≥ l. Each operator is bounded,
with no uniform bound required. Finiteness means integrability of
the nonnegative spectral density.
-/

namespace FromAxioms.RelativeGraph
open DoubleCommutant CutEntropy Set Submodule Filter Topology Real MeasureTheory
open scoped InnerProductSpace ClosedSubmodule
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x y : H} {M : Algebra H} {r : Param}

variable {A : ℝ → VonNeumannAlgebra H} (inc : Monotone (fun t => (A t).toStarSubalgebra))
    (a : H) (ha : ‖a‖ = 1) (cyc : ∀ t, Cyclic (A t).toStarSubalgebra a)

def family : Graphs (States H) (Pair H) :=
  system (fun t => (A t).toStarSubalgebra) inc a ha cyc
    (continuous_subtype_val (p:=fun x : H => ‖x‖ = 1)) (fun x => x.property)

theorem finite_recovery (x : States H) (l : ℝ)
    (i : Integrable ((family inc a ha cyc).deficit x l) spectralMeasure) :
    ∃ y : ℕ → States H, Tendsto y atTop (𝓝 x) ∧
      (∀ n, ∃ T : (A l).toStarSubalgebra, (y n).val = T.val a) ∧
      ∀ t, l ≤ t →
        Integrable ((family inc a ha cyc).deficit x t) spectralMeasure ∧
        (∀ n, Integrable ((family inc a ha cyc).deficit (y n) t) spectralMeasure) ∧
        Tendsto (fun n => (family inc a ha cyc).entropy spectralMeasure (y n) t) atTop
          (𝓝 ((family inc a ha cyc).entropy spectralMeasure x t)) := by
  let G := family inc a ha cyc
  obtain ⟨y,lim,pr⟩ := prepare_sequence (A l) (cyc l) x
  have meas (z : States H) (t : ℝ) : AEStronglyMeasurable (G.deficit z t) spectralMeasure :=
    (spectral_continuity inc a ha cyc continuous_subtype_val
      (fun z : States H => z.property) z t).aestronglyMeasurable
  refine ⟨y,lim,?_,?_⟩
  · intro n
    obtain ⟨r,h⟩ := pr n
    obtain ⟨T,ht,_⟩ := h.prep
    exact ⟨T,ht⟩
  intro t ht
  have maj (n : ℕ) : ∀ᵐ r ∂spectralMeasure, ‖G.deficit (y n) t r‖ ≤ envelope (G.deficit x l) r := by
    obtain ⟨s,h⟩ := pr n
    refine ae_of_all _ fun r => ?_
    rw [Real.norm_of_nonneg (G.nonneg (y n) t r)]
    exact (G.decreasing (y n) ht r).trans (domination h x.property (G.nonneg x l) r)
  refine ⟨i.mono' (meas x t) (ae_of_all _ fun r => ?_),
    fun n => (envelope_integrable i).mono' (meas (y n) t) (maj n),?_⟩
  · rw [Real.norm_of_nonneg (G.nonneg x t r)]
    exact G.decreasing x ht r
  exact tendsto_integral_filter_of_dominated_convergence
    (F:=fun n => G.deficit (y n) t) (f:=G.deficit x t) _
    (.of_forall fun n => meas (y n) t) (.of_forall maj) (envelope_integrable i)
    (ae_of_all _ fun r => (G.continuous t r).continuousAt.tendsto.comp lim)

end
end FromAxioms.RelativeGraph
