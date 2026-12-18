import math.PulseCausality
import physics.Axioms
import physics.ExperimentalConditions
import physics.FieldLocality

namespace Theory.PulseCausality
noncomputable section
open Axioms ExperimentalConditions FieldLocality ModelOperations LabInterference ObserverSpectrum
  TensorProduct LocalPairs PremiseLinks SpinStatistics

variable {Frame Link ι F H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (S : Experiment Frame (F × F) Link) (φ : InteractingStatistics.Field ι F H n)
    (K : PulseStatistics.Controls φ)

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Port O)

/-- The binary probabilities in the existing pulse experiment agree. -/
theorem no_disturbance (forward : A23 S.dt) (record : FieldDetection S (paired φ K))
    (speed : A24 S.dt S.dist) :
    ∃ c : ℝ, 0 < c ∧ (∀ i l, (S.dist i l : ℝ) ≤ c * S.dt i l) ∧
      (Separated S c φ.sep → PulseStatistics.no_disturbance φ K D) := by
  obtain ⟨c,hc,bound,loc⟩ := spacelike_commutation S _ forward record speed
  refine ⟨c,hc,bound,?_⟩
  intro sep f a g b hfg hab hfb hag U hu V hv x hx z hz r hr t ht er et
  rw [frequency D ht et, frequency D hr er]
  exact (loc _ _ (sep f a g b hfg hab hfb hag)).fringe U hu V hv x hx z hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℂ F]
    (M : Multiplet ι F H E n)

include D in
/-- The paired-field proof with its no-disturbance premise discharged. -/
theorem general_spin_statistics (P : PulseStatistics.Controls (field M))
    (T : Translations (field M)) (forward : A23 S.dt)
    (record : FieldDetection S (paired (field M) P)) (speed : A24 S.dt S.dist)
    (ha : ∀ i, M.adj (M.adj i) = i)
    (hu : ∀ i, M.up (M.adj i) = M.up i) (hd : ∀ i, M.down (M.adj i) = M.down i)
    (active : ∃ i v, M.X i v ≠ 0 ∧ Nonempty (SpacetimeFields.Tests (field M) i)) :
    ∃ c : ℝ, 0 < c ∧ (∀ i l, (S.dist i l : ℝ) ≤ c * S.dt i l) ∧
      (Separated S c M.sep → ∀ i j f g, M.sep f g →
        (Even n → M.X i f * M.X j g = M.X j g * M.X i f) ∧
        (Odd n → M.X i f * M.X j g = -(M.X j g * M.X i f))) := by
  obtain ⟨c,hc,bound,nd⟩ := no_disturbance S (field M) P D forward record speed
  exact ⟨c,hc,bound,fun sep =>
    PulseStatistics.general_spin_statistics D M P T (nd sep) ha hu hd active⟩

section Modes
open Matrix

variable {Site G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (R : Experiment Frame Site Link) (L : FieldLocality.Controls Site G) (Ω : H)

/-- Pass from the field experiments to the existing free-field proof.
The field form, frame law and laboratory implementation are still inputs. -/
theorem free_statistics (forward : A23 R.dt) (record : FieldDetection R L)
    (speed : A24 R.dt R.dist) (C D : (Fin 4 → ℝ) → ℂ) (κ lam : ℂ) (ε ζ : ℝ)
    (hF : GivenField C D κ lam ε ζ)
    (hD : ∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, IsFrameChange Λ → IsProper Λ → KeepsTime Λ →
      ∀ x, D (Λ *ᵥ x) = D x)
    (hε : ε = 1 ∨ ε = -1) (hζ : ζ = 1 ∨ ζ = -1) :
    ∃ c : ℝ, 0 < c ∧ (∀ i l, (R.dist i l : ℝ) ≤ c * R.dt i l) ∧
      (Realizes R L Ω c ζ C → Microcausal C ∧ ζ * ε = -1 ∧ ‖κ‖ = ‖lam‖) := by
  obtain ⟨c,hc,bound,loc⟩ := spacelike_commutation R L forward record speed
  refine ⟨c,hc,bound,fun model => ?_⟩
  have causal : Microcausal C := by
    intro x hx
    obtain ⟨p,q,far,tag⟩ := model x hx
    exact contraction R L Ω (loc p q far) tag
  exact ⟨causal,statistics_from_microcausality _ _ _ _ _ _ causal hF hD hε hζ⟩
end Modes
end
end Theory.PulseCausality
