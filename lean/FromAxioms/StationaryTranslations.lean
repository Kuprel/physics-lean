import FromAxioms.PartOnePremises
import FromAxioms.JointMomentum

/-!
# The momentum measurement of a stationary translation experiment

Parametrize the displacements by momentum dual coordinates. The real
linear time coordinate can have either sign. The other displacements
compose additively. There is no one-parameter group law among the inputs.
-/
namespace FromAxioms.StationaryTranslations
open MeasureTheory SpinFrame TranslationAlgebra JointMomentum PartOnePremises
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (g : Parameter → ℝ → ℝ → E ≃ₗᵢ[ℂ] E) (time : Parameter →ₗ[ℝ] ℝ)
  (zero : ∀ x, g 0 0 0 x = x)
  (comp : ∀ L K a b c, g L b c * g K a b = g (L+K) a c)
  (s1 : ∀ L, TimeShift (g L))
  (cont : ∀ x, Continuous fun L => g L 0 (time L) x)

def action : Action E where
  U L := g L 0 (time L)
  zero x := by rw [map_zero]; exact zero x
  add L K x := by
    have e := s1 L 0 (time L) (time K)
    rw [zero_add] at e
    rw [map_add, ← comp L K 0 (time K), e]
    rfl
  strong := cont

variable [CompleteSpace E]
local notation "T" => action g time zero comp s1 cont

theorem measurement :
    (∀ x, P T MeasurableSet.univ x = x) ∧
    (∀ {s : Set Four} (hs : MeasurableSet s), IsSelfAdjoint (P T hs)) ∧
    (∀ {s t : Set Four} (hs : MeasurableSet s) (ht : MeasurableSet t) x,
      P T hs (P T ht x) = P T (hs.inter ht) x) ∧
    (∀ (s : ℕ → Set Four) (hs : ∀ n, MeasurableSet (s n))
       (_ : Pairwise (Function.onFun Disjoint s)) (x : E),
       HasSum (fun n => P T (hs n) x) (P T (MeasurableSet.iUnion hs) x)) ∧
    (∀ {s : Set Four} (hs : MeasurableSet s) x, ‖P T hs x‖ ^ 2 = (law T x).real s) ∧
    ∀ x L, charFunDual (law T x) L = ⟪x, g L 0 (time L) x⟫_ℂ :=
  spectral T

end
end FromAxioms.StationaryTranslations
