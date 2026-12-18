import math.MeasurementMixtures
import math.PerfectReadout

/-! # Extending a binary test from the omitted-outcome face -/
namespace Theory.TestExtension
open Theory Matrix
open Theory.StateAutomorphisms Theory.KadisonWigner Theory.UnitaryActions
open Theory.StateEffects Theory.ModelOperations Theory.LevelFace
open Theory.StateCount Theory.ManyTables Theory.QuantumTheory
open Theory.Universal Theory.ManyBitPauli
open Theory.OmitOutcome
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 800000

open Theory.MeasurementMixtures
variable {F : ℕ → StateCount.System} (O : Family F) {k : ℕ}

/-- Pull a physical test back through the chart and represent its
probabilities by a matrix effect. -/
theorem as_effect {S : StateCount.System} (L : Operations S.Space)
    (w : Apart.Weight S) (hw : L.states = Apart.base w)
    {n : ℕ} {C : S.Space →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hs : Set.BijOn C L.states (densities (Fin n)))
    (f : Module.Dual ℝ S.Space) (hf : f ∈ L.effects) :
    ∃ E, Effect E ∧ ∀ x ∈ L.states, f x = odds E (C x) := by
  have inj := faithful w (D := C) (hw ▸ hs)
  let T := (f ∘ₗ C.leftInverse).toAffineMap
  have inv (x) : T (C x) = f x := by
    change f (C.leftInverse (C x)) = f x
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
  obtain ⟨E,he,eq⟩ := affine_effect T (by
    intro X hX
    obtain ⟨x,hx,rfl⟩ := hs.surjOn hX
    rw [inv]
    exact L.valid f hf hx)
  exact ⟨E,he,fun x hx => (inv x).symm.trans (eq (hs.mapsTo hx))⟩
end
end Theory.TestExtension
