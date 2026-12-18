import math.SliceReadings
import math.SpectralBounds
import physics.LocalVacuumCyclicity
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open Filter Topology MeasureTheory TranslationSpectrum LocalVacuumCyclicity
  SpinFrame SpinStatistics HaagRigidity ExperimentalConditions
open scoped InnerProductSpace

variable {T R Q : Type*} [AddCommGroup T] [Module ℝ T] [AddCommGroup R] [Module ℝ R]
  [AddCommGroup Q] [Module ℝ Q] {m : ℝ}

open SliceReadings

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : Pulses T R Q}

namespace SliceReadings

theorem integrate {G : Grid} {f : Four → ℂ} {y : ℂ} (h : DistantSamples G f y) :
    y = ∫ x, f x ∂μ := by
  obtain ⟨b,hb,bd⟩ := h.bound
  exact tendsto_nhds_unique h.limit (tendsto_sample G f h.resolved hb bd)

variable (h : E73 P m) {D : Data Four H} {L : Bool → StrongDual ℝ Four}
  {j : E →ₗᵢ[ℂ] H} {Ω : E} {Φ : T →ₗ[ℝ] Module.End ℂ E}
  {W : Four → ℂ} {radius : R → ℝ} {weight : R → ℝ → ℝ → Four → ℂ}
  {grid : R → ℝ → ℝ → Grid}

def readings (P : Pulses T R Q) (m : ℝ) (D : Data Four H) (L : Bool → StrongDual ℝ Four)
    (j : E →ₗᵢ[ℂ] H) (Ω : E) (Φ : T →ₗ[ℝ] Module.End ℂ E) (W : Four → ℂ)
    (radius : R → ℝ) (weight : R → ℝ → ℝ → Four → ℂ) (grid : R → ℝ → ℝ → Grid) : Prop :=
  ∀ g t u, radius g < margin t u →
    let v := j (Φ (wave P m g) Ω)
    DistantSamples (grid g t u) (fun x => weight g t u x * W x)
      ⟪v,D.T (t • L true + u • L false) v⟫_ℂ

theorem far_pairing (r : readings P m D L j Ω Φ W radius weight grid) :
    FarPairing (ofSpan (P := P) (m := m) h) D L j Ω Φ W radius weight :=
  fun g t u e => integrate (r g t u e)

variable [CompleteSpace H] {E₀ H₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] {Ω₀ : E₀}
  {probe : ℝ → ℕ → Q × Q}

include h in
theorem rigidity {J : Type*} (D₀ : Data Four H₀) (pos : Spectrum D L)
    (j₀ : E₀ →ₗᵢ[ℂ] H₀) (Φ₀ : T →ₗ[ℝ] Module.End ℂ E₀)
    (free : ∀ g, Φ₀ (wave P m g) = 0)
    (U : E ≃ₗᵢ[ℂ] E₀) (vac : U Ω = Ω₀)
    (equal : ∀ a x, U (Φ (P.value a) x) = Φ₀ (P.value a) (U x))
    (velocity : ∀ b x, U (Φ (P.velocity b) x) = Φ₀ (P.velocity b) (U x))
    (K : Kernel Ω (fun a => Φ (P.value a)) probe)
    (K₀ : Kernel Ω₀ (fun a => Φ₀ (P.value a)) probe)
    (test : readings P m D L j Ω Φ K.W radius weight grid)
    (test₀ : readings P m D₀ L j₀ Ω₀ Φ₀ K₀.W radius weight grid)
    (B : R → J → Module.End ℂ E)
    (cyclic : ∀ g, CyclicIsometry.Total (fun i => B g i Ω))
    (comm : ∀ g i, Commute (Φ (wave P m g)) (B g i))
    (hermitian : ∀ f x y, ⟪x,Φ f y⟫_ℂ = ⟪Φ f x,y⟫_ℂ) :
    (∀ g, Φ (wave P m g) = 0) ∧ ∀ f x, U (Φ f x) = Φ₀ f (U x) :=
  HaagRigidity.rigidity (ofSpan (P := P) (m := m) h) D D₀ L pos j j₀ Φ Φ₀ free U vac equal velocity K K₀
    radius weight (far_pairing h test) (far_pairing h test₀) B cyclic comm hermitian
end SliceReadings
end
end Theory
