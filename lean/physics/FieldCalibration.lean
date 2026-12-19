import math.FieldCalibration
import math.WeakGravity
import physics.PhotonSource
import math.FiniteCounts

namespace Theory.FieldCalibration
noncomputable section
open Set Filter Topology Axioms Forces

section Metric
open WeakField VariationalResponse

/-- A smooth linear contact term already fails the required Ward law. -/
theorem contact :
    PhotonSource.physics 1 ∧ ¬ Regular (fun _ => ContinuousLinearMap.id ℝ Field) :=
  ⟨PhotonSource.light_mode_undetermined.2.1,contact_not_regular⟩

/-- Even a regular response does not determine the spectral support.
The zero symbol allows a disturbance with nonzero tidal curvature.
The singleton zero spectrum is frame invariant and bounded below. -/
theorem uncovered :
    PhotonSource.physics 1 ∧ Regular 0 ∧
    (∀ L : Frame, ∀ k ∈ ({0} : Set Vec), Matrix.mulVec L k ∈ ({0} : Set Vec)) ∧
    ¬ CoversWaves 0 {0} :=
  ⟨PhotonSource.light_mode_undetermined.2.1,zero_symbol_uncovered⟩
end Metric

section Electromagnetism
open LocalInertial

/-- A linear four-derivative term cannot be represented by the
homogeneous two-derivative ansatz. -/
theorem higher_order :
    PhotonSource.physics 1 ∧
    ¬ ∃ a b : ℝ, ∀ (k A : Fin 4 → ℝ) i, candidate1 a b k A i = (ksq k)^2 * A i :=
  ⟨PhotonSource.light_mode_undetermined.2.1,fourth_order_obstruction⟩
end Electromagnetism

section Time
open PartOnePremises

/-- Compare the same preparation and readout with two clock origins.
The topology on devices is recovered from their separating probabilities. -/
theorem stationary {M I : Type*} [Group M] [TopologicalSpace M]
    (E : ℝ → ℝ → M) (read : M → I → ℝ) (cal : Topology.IsEmbedding read)
    (frameAgreement : A20 (fun a : ℝ => fun t : ℝ × ℝ => read (E (t.1+a) (t.2+a))))
    (seq : ∀ t s u, E s u * E t s = E t u)
    (varies : ∀ i, Continuous fun t => read (E 0 t) i) :
    TimeShift E ∧ Continuous (E 0) ∧ E 0 0 = 1 ∧
    ∀ s t, E 0 (s+t) = E 0 s * E 0 t :=
  stationary_of_readings E read cal (fun t s a i => by
    simpa only [add_zero] using frameAgreement a 0 (t,s) i) seq varies
end Time

section Light
open PhotonFromStability PhotonElimination PhotonAction PhotonEnergy MassiveResponse

-- Preserve the original named arguments for callers of the stability result.
set_option linter.unusedVariables false in
/-- A homogeneous, source-free, static solution with a nonzero light
component is enough. Its field strength can vanish. The conclusion is
a propagating null solution with nonzero field strength. -/
theorem static_iff_light {M g b d u v : ℝ} {G : Type*} {s : G → Set ℝ}
    (floor : A24 s) (gen : PhotonStability.EnergyProbe → G)
    (trials : PhotonSource.ProbeBounds (fun i => s (gen i)) M g b d u v) (mass : 0 < M) :
    lightMode M g b d u v ↔
      ∃ A B, A ≠ 0 ∧ extremum M g b d u v 0 0 A B :=
  static_iff_light_general
end Light
end
end Theory.FieldCalibration
