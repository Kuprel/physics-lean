import math.LaboratoryCalibration

/-!
# Compactness and the set of available tests

On a spanning state space with uniform test approximation, compactness of the observed tests
is equivalent to exact test closure. The proof uses a basis chosen from
the preparations. A compact setting space can then be constructed.
A finite list of fixed tests preceded only by onto controls cannot
approximate every admissible response on a nonempty normalized system.
-/
namespace Theory.EffectReadings
noncomputable section
open Set ModelOperations OperationalProperties LaboratoryCalibration BitTestLimits

variable {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W)

def Complete : Prop := ∀ e : Module.Dual ℝ W, MapsTo e O.states (Icc 0 1) → e ∈ O.effects

theorem mixtures (full : Complete O) : measurement_mixtures O := by
  intro e he f hf p q hp hq sum
  apply full
  intro x hx
  exact (convex_Icc (0:ℝ) 1) (O.valid e he hx) (O.valid f hf hx) hp hq sum

/-- Completeness allows mixtures even when the preparations span
only a proper subspace. -/
theorem compact (full : Complete O) : IsCompact (readings O '' O.effects) := by
  have eq : O.effects = {e : Module.Dual ℝ W | MapsTo e O.states (Icc (0 : ℝ) 1)} :=
    Set.ext fun e => ⟨O.valid e,full e⟩
  rw [eq]
  exact valid_readings O.states

/-- Continuous settings for a compact parameter space of measured responses.
This parameterizes the observations. -/
theorem settings (spans : Submodule.span ℝ O.states = ⊤)
    (hc : IsCompact (readings O '' O.effects)) :
    ∃ d : ↥(readings O '' O.effects) → Module.Dual ℝ W,
      CompactSpace ↥(readings O '' O.effects) ∧ O.effects = range d ∧
      ∀ x ∈ O.states, Continuous fun i => d i x := by
  choose d hd eq using fun i : ↥(readings O '' O.effects) => i.property
  refine ⟨d,isCompact_iff_compactSpace.mp hc,?_,?_⟩
  · ext e
    constructor
    · intro he
      let i : ↥(readings O '' O.effects) := ⟨_,mem_image_of_mem (readings O) he⟩
      exact ⟨i,LinearMap.ext_on spans fun x hx => congrFun (eq i) ⟨x,hx⟩⟩
    · rintro ⟨i,rfl⟩
      exact hd i
  · intro x hx
    have read : (fun i => d i x) = (fun i => i.val (⟨x,hx⟩ : O.states)) :=
      funext fun i => congrFun (eq i) ⟨x,hx⟩
    rw [read]
    exact (continuous_apply _).comp continuous_subtype_val
end
end Theory.EffectReadings
