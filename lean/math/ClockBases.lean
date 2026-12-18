import math.ClockProbes

/-!
# Measurability on finite sets of spanning probes

The existence and size of the finite lists follow from linear algebra.
For stationary changes the regularity hypothesis is equivalent to
continuity of the observable readings.
-/
namespace Theory.Clock
open ModelOperations Submodule
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : Operations V}
  {g : ℝ → Module.End ℝ V}

def FiniteReadings {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)
    (evolve : ℝ → Module.End ℝ V) : Prop :=
  ∃ (P : Finset V) (T : Finset (Module.Dual ℝ V)),
    (P : Set V) ⊆ O.states ∧ (T : Set (Module.Dual ℝ V)) ⊆ O.effects ∧
    Submodule.span ℝ (P : Set V) = ⊤ ∧
    Submodule.span ℝ (T : Set (Module.Dual ℝ V)) = ⊤ ∧
    ∀ x ∈ P, ∀ e ∈ T, Measurable fun t => e (evolve t x)

theorem FiniteReadings.spans (h : FiniteReadings O g) :
    span ℝ O.states = ⊤ ∧ span ℝ O.effects = ⊤ := by
  obtain ⟨P,T,hP,hT,sp,st,_⟩ := h
  exact ⟨top_unique (sp ▸ span_mono hP), top_unique (st ▸ span_mono hT)⟩

theorem FiniteReadings.all (h : FiniteReadings O g) (x : V) (e : Module.Dual ℝ V) :
    Measurable fun t => e (g t x) := by
  obtain ⟨_,_,_,_,sp,st,meas⟩ := h
  exact measurable_of_spanning g sp st meas x e

variable [FiniteDimensional ℝ V]

theorem FiniteReadings.of_readings (sp : span ℝ O.states = ⊤) (st : span ℝ O.effects = ⊤)
    (meas : ∀ x ∈ O.states, ∀ e ∈ O.effects, Measurable fun t => e (g t x)) :
    FiniteReadings O g := by
  obtain ⟨P,T,hP,hT,sP,sT,_,_⟩ := finite_probes O sp st
  exact ⟨P,T,hP,hT,sP,sT,fun x hx e he => meas x (hP hx) e (hT he)⟩

theorem FiniteReadings.iff_readings :
    FiniteReadings O g ↔ span ℝ O.states = ⊤ ∧ span ℝ O.effects = ⊤ ∧
      ∀ x ∈ O.states, ∀ e ∈ O.effects, Measurable fun t => e (g t x) :=
  ⟨fun h => ⟨h.spans.1,h.spans.2,fun x _ e _ => h.all x e⟩,
    fun ⟨sp,st,m⟩ => FiniteReadings.of_readings sp st m⟩

theorem FiniteReadings.stationary_iff (D : ℝ → O.changesˣ)
    (law : ∀ s t, D (s+t) = D s * D t) :
    FiniteReadings O (fun t => operator O (D t)) ↔
      span ℝ O.states = ⊤ ∧ span ℝ O.effects = ⊤ ∧
      ∀ x ∈ O.states, ∀ e ∈ O.effects, Continuous fun t => e (operator O (D t) x) := by
  constructor
  · intro h
    exact ⟨h.spans.1,h.spans.2,fun x _ e he =>
      continuous_of_measurable O h.spans.1 h.spans.2 D law h.all x e he⟩
  · rintro ⟨sp,st,c⟩
    exact FiniteReadings.of_readings sp st (fun x hx e he => (c x hx e he).measurable)

/-- A clock which does nothing needs only the spanning conditions. -/
theorem FiniteReadings.constant_iff (f : Module.End ℝ V) :
    FiniteReadings O (fun _ => f) ↔ span ℝ O.states = ⊤ ∧ span ℝ O.effects = ⊤ :=
  ⟨FiniteReadings.spans, fun ⟨sp,st⟩ => FiniteReadings.of_readings sp st (fun _ _ _ _ => measurable_const)⟩

end
end Theory.Clock
