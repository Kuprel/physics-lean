import math.PacketPulse

/-!
# Exact sampling criterion for the Einstein–Maxwell plane waves

The same set of spatial frequencies is sampled at every observation time.
The two requirements are independent. No amount of spatial resolution fills
a time gap, and continuous observation cannot recover a missed quadratic form.
-/

namespace Theory.EinsteinGeometry.Wave.Profiles
noncomputable section
open JacobiEvolution
open scoped Matrix.Norms.Operator

/-- Metric identification in the fixed wave chart at known coupling. -/
def Determines (κ s : ℝ) (T : Set ℝ) (D : Set (Probe 2)) : Prop :=
  ∀ X Y : Profiles, X.κ = κ → Y.κ = κ →
    (∀ t ∈ T, ∀ v ∈ D, X.field.reading s t v = Y.field.reading s t v) →
    X.wave.patch.g = Y.wave.patch.g

variable {κ : ℝ} {T : Set ℝ} {D : Set (Probe 2)}

/-- The two metrics have the same projected curvature at the sampled times.
Even the Fourier powers at *all* spatial frequencies agree at those times. -/
theorem time_gap (hk : 0 < κ) (s : ℝ) (miss : ¬ Dense T) :
    ∃ X Y : Profiles, X.κ = κ ∧ Y.κ = κ ∧ X.wave.patch.g ≠ Y.wave.patch.g ∧
      ∀ t ∈ T, X.field.K t = Y.field.K t ∧
        ∀ v, X.field.reading s t v = Y.field.reading s t v := by
  obtain ⟨F,a,b,ne,h⟩ := PacketPulse.hidden s miss
  obtain ⟨X,x,e⟩ := realize a (fun t => (b t).trace_pos) hk
  obtain ⟨Y,y,f⟩ := realize (F := oscillator) contDiff_const (fun _ => Matrix.PosDef.one.trace_pos) hk
  refine ⟨X,Y,x,y,fun g => ne (e.symm.trans (((X.metric_iff Y).mp g).trans f)),?_⟩
  intro t ht
  rw [e,f]
  refine ⟨(h t ht).1,fun v => ?_⟩
  rw [Tidal.reading_formula, Tidal.reading_formula, (h t ht).2, oscillator_width]

theorem sampling_iff (hk : 0 < κ) (s : ℝ) :
    Determines κ s T D ↔ Dense T ∧ Separates D := by
  constructor
  · intro correct
    constructor
    · by_contra miss
      obtain ⟨X,Y,x,y,ne,h⟩ := time_gap hk s miss
      exact ne (correct X Y x y fun t ht v _ => (h t ht).2 v)
    · by_contra miss
      obtain ⟨F,G,a,b,c,d,ne,h⟩ := indistinguishable s miss
      obtain ⟨X,x,rfl⟩ := realize a (fun t => (c t).trace_pos) hk
      obtain ⟨Y,y,rfl⟩ := realize b (fun t => (d t).trace_pos) hk
      have eq := (X.metric_iff Y).mp (correct X Y x y fun t _ => h t)
      exact ne (congrArg (fun F : Tidal 2 => F.K s) eq)
  · rintro ⟨dense,sep⟩ X Y _ _ h
    have cont (F : Tidal 2) : Continuous (F.width s) :=
      continuous_iff_continuousAt.mpr fun t => (F.width_rate s t).continuousAt
    have eq : X.field.width s = Y.field.width s :=
      Continuous.ext_on dense (cont _) (cont _)
        fun t ht => X.field.width_eq s t Y.field sep (h t ht)
    apply (X.three_iff_metric Y s).mp
    intro t i
    rw [Tidal.reading_formula, Tidal.reading_formula, eq]

theorem three_frequencies_iff (hk : 0 < κ) (s : ℝ) :
    Determines κ s T (Set.range three) ↔ Dense T :=
  (sampling_iff hk s).trans (and_iff_left three_separate)

end
end Theory.EinsteinGeometry.Wave.Profiles
