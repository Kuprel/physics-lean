import math.WaveTomography

/-!
# An unchanged Gaussian at a classical focus

With the fixed launch normalization, three constant power histories
characterize the unit oscillator. The corresponding parallel Jacobi
matrix vanishes at π/2. The packet width is the identity throughout.
-/

namespace Theory.JacobiEvolution
noncomputable section
open Matrix Raychaudhuri
open scoped Matrix.Norms.Operator Real

def oscillator : Tidal 2 := ⟨fun _ => 1, continuous_const, fun _ => isSymm_one⟩

theorem oscillator_width (s : ℝ) : oscillator.width s = fun _ => 1 := by
  apply oscillator.width_unique s _ (fun _ => 0) (fun _ => 1) rfl rfl rfl
  all_goals
    intro t
    simp only [oscillator, transpose_zero, add_zero, one_mul, sub_self, mul_zero,
      zero_mul, neg_zero]
    exact hasDerivAt_const _ _

theorem oscillator_focus : J oscillator.K 0 (1,0) (π/2) = 0 := by
  have h := congrArg Prod.fst (unique oscillator.cont 0 (π/2) (example_bundle (m := 2)))
  simpa [J, oscillator] using h.symm

/-- The comparison is with the reading at launch, including when
the classical position block becomes singular. -/
theorem stationary_iff (F : Tidal 2) (s : ℝ) :
    (∀ t i, F.reading s t (three i) = F.reading s s (three i)) ↔
    ∀ t, F.K t = 1 := by
  have stable (t v) : oscillator.reading s t v = F.reading s s v := by
    rw [Tidal.reading_formula,Tidal.reading_formula,oscillator_width,(F.start s).1]
  constructor
  · intro h
    have e : F.K = oscillator.K := by
      apply F.recovery s oscillator three_separate
      rintro t _ ⟨i,rfl⟩
      rw [h, stable]
    exact fun t => congrFun e t
  · intro h
    have e : F = oscillator := by
      have a : F.K = oscillator.K := funext h
      cases F; unfold oscillator at *; congr
    intro t i
    exact (congrArg (fun G : Tidal 2 => G.reading s t (three i)) e).trans (stable _ _)

/-- This coexistence occurs in the exact Einstein–Maxwell family
at every positive value of the coupling. -/
theorem focused_packet {κ : ℝ} (hk : 0 < κ) :
    ∃ X : EinsteinGeometry.Wave.Profiles, X.κ = κ ∧
      J X.field.K 0 (1,0) (π/2) = 0 ∧ (∀ t, X.field.width 0 t = 1) ∧
      ∀ t v, X.field.reading 0 t v = X.field.reading 0 0 v := by
  obtain ⟨X,he,h⟩ := EinsteinGeometry.Wave.Profiles.realize (F := oscillator)
    contDiff_const (fun _ => PosDef.one.trace_pos) hk
  refine ⟨X,he,?_⟩
  rw [h]
  refine ⟨oscillator_focus, fun t => congrFun (oscillator_width 0) t, ?_⟩
  intro t v
  rw [Tidal.reading_formula,Tidal.reading_formula,oscillator_width]

end
end Theory.JacobiEvolution
