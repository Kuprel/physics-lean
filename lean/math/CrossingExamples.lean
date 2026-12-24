import math.RecordCrossing

/-!
# A record crossing a complete sheet and an escaping current

The focusing example closes at π/2. Its longitudinal current has no
outgoing component and gives a nonempty initial record with zero flux
at the starting edge. A second example sends all entropy out of the
end face of a finite slab.
-/

namespace Theory.Spacelike.Example
noncomputable section
open Set MeasureTheory Filter Real AreaCapacity Raychaudhuri LightSheets NullSlabFlux

variable {G ℏ : ℝ}

def current (G ℏ : ℝ) : Current where
  area z := Real.cos z.2 ^ 2
  density z := z.2 / (2 * (G * ℏ))
  flow _ := 0
  dt _ := 0
  dx _ := 0
  side _ := 0

def weight (a : ℝ) : Measure Unit := a.toNNReal • Measure.dirac ()

theorem weighted (a b : ℝ) (ha : 0 ≤ a) : (∫ _y : Unit, b ∂weight a) = a * b := by
  rw [weight, integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def,
    Real.coe_toNNReal _ ha, smul_eq_mul]

/-- A constant null current parallel to the sheet exits at x = 1. -/
def escaping : Current := ⟨fun _ => 1, fun _ => 1, fun _ => 1, 0, 0, 0⟩

def flat : Beam := ⟨fun _ => 1, 0, 0, 0, 0, 0⟩

theorem escaping_local : escaping.Along flat 1 := by
  have hc : Continuous (fun _ : ℝ × ℝ => (1 : ℝ) * 1) := continuous_const
  have h0 : Continuous (0 : Profile) := continuous_zero
  refine ⟨zero_le_one, hc, hc, h0, h0, h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t _ => hasDerivAt_const t (1 * 1 : ℝ)
  · exact fun _ x => hasDerivAt_const x (1 * 1 : ℝ)
  · exact fun _ _ _ _ => by norm_num [Current.u, Current.v, escaping]
  · exact fun _ _ _ _ => by norm_num [Current.production, escaping]
  · intro x _
    simp [flat, escaping, Beam.area]
  · intro x _
    simp [flat, escaping]

theorem leakage_matters :
    initial escaping.u 1 = 1 ∧ face escaping.v 1 = 1 ∧
    flat.entropy 1 = 0 ∧ flat.entropy 1 < initial escaping.u 1 := by
  have he : face escaping.v 1 = 1 := by simp [face, Current.v, escaping]
  have hz : flat.entropy 1 = 0 := by simp [Beam.entropy, flat]
  have hb := escaping_local.balance
  rw [he, hz] at hb
  simp [through, Current.production, escaping] at hb
  change initial escaping.u 1 = 1 at hb
  exact ⟨hb, he, hz, by rw [hz, hb]; norm_num⟩

end
end Theory.Spacelike.Example
