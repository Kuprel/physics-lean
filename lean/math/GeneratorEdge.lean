import math.TimePolarization
import math.PositiveGenerator
import math.TranslationMeasure
import math.SourceDictionary

/-!
# Reconstruction under the Hamiltonian lower bound

For a strongly continuous unitary time group, nonnegative energy on
the strong derivative domain suffices for time continuation. Use the
Cayley representation of the generator, its scalar vector measures
and polarization. Continuous and discrete spectra are both allowed.
-/
namespace Theory.TimeEdge
noncomputable section
set_option autoImplicit false
open Stone StoneSpectral StoneConverse PositiveTranslation MeasureTheory
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem spectrum_boundary {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (M : Model X H)
    (hp : ∀ z, 0 ≤ (M.b z / M.r z).re) : Admissible (flow M) := by
  apply diagonal_suffices
  intro x
  let μ := VectorMeasure.law M.calcOp x
  have pos (z : X) : 0 ≤ -momentum M z := by simpa only [momentum,neg_neg] using hp z
  apply of_integral (integrable_const (μ := μ) (1:ℂ)) (measurable_p M).neg (ae_of_all _ pos)
  intro t
  change _ = CutEntropy.amp ((flow M).U (-t)) x
  rw [characteristic]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [SpectralPrimitive.wave,SpectralPhases.wave,Pi.neg_apply,one_mul,Complex.ofReal_mul,Complex.ofReal_neg]
  congr 1
  ring

theorem Positive.admissible {F : Flow H} (h : Positive F) : Admissible F := by
  let s := Stone.self_adjoint F
  have e : flow (model s) = F := StoneConverse.flow_unique _ _ (generates s)
  rw [← e] at h ⊢
  exact spectrum_boundary (model s) (cayley_positive s h)

end
end Theory.TimeEdge

namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open CyclicDictionary CyclicIsometry HamiltonianDictionary Set MeasureTheory

variable {H K X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [Measure.IsOpenPosMeasure (volume : Measure X)]
    {F : Stone.Flow H} {G : Stone.Flow K} {A : X → H →L[ℂ] H} {B : X → K →L[ℂ] K}
    {v : H} {w : K} {a b : ℝ} {adj : X → X}

theorem positive_source_iff (hf : TimeEdge.Positive F) (hg : TimeEdge.Positive G)
    (hv : ∀ t, F.U t v = v) (hw : ∀ t, G.U t w = w)
    (ha : Continuous A) (hb : Continuous B)
    (pa : Paired (observe A id) adj) (pb : Paired (observe B id) adj)
    (ta : Total (word (alphabet F A id) v)) (tb : Total (word (alphabet G B id) w)) (hab : a < b) :
    Weak (Ioo a b ×ˢ univ) (functional F A v) (functional G B w) ↔
    Duality v w (action F) (action G) (observe A id) (observe B id)
      (functional F A v) (functional G B w) :=
  source_iff ⟨ha,hf.admissible,hv,pa,ta⟩ ⟨hb,hg.admissible,hw,pb,tb⟩ hab

end
end Theory.SpatialSource
