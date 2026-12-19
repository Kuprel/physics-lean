import math.VectorReadings
import physics.Axioms
import physics.ExperimentalConditions
import physics.PhotonSource
import physics.TrialBounds

namespace Theory
noncomputable section
open Axioms ExperimentalConditions Matrix CoordinateChange Forces LocalInertial PhotonCalibration
  PhotonEnergy PhotonFromStability Filter Topology Set

open VectorReadings

namespace VectorReadings
variable {J : Probe}

/-- Even a readout defined on whole profiles is fixed by the first derivatives. -/
theorem first_order (h : E102 J) {F : Profile} {N : Fin 4 → Mat 4 ℝ}
    (skew : Skew F) (origin : ∀ a, F a 0 = F 0 0)
    (diff : ∀ a i j, HasDerivAt (fun t => F a t i j) (N a i j) 0) :
    J F = source N := by
  have d := fun a i j => (diff a i j).differentiableAt
  have eq : J F = derivativeProbe F := funext fun b =>
    tendsto_nhds_unique (h F skew origin d b) (flux_limit d b)
  exact eq.trans (derivative_source diff)

theorem linear_profile (h : E102 J) (M : Mat 4 ℝ) (N : Fin 4 → Mat 4 ℝ)
    (hm : Mᵀ = -M) (hn : ∀ a, (N a)ᵀ = -N a) :
    J (line M N) = source N := by
  apply first_order h
  · intro a t
    simp [line,transpose_add,transpose_smul,hm,hn,smul_neg,add_comm]
  · intro a
    simp [line]
  · intro a i j
    simpa [line] using (((hasDerivAt_id' (0:ℝ)).mul_const (N a i j)).const_add (M i j))

theorem calibrated (h : E102 J) {R : Type*} [CommRing R] [Algebra ℝ R]
    (δ : Fin 4 → Derivation ℝ R R) (p : R →ₐ[ℝ] ℝ) (x : Fin 4 → R)
    (hx : Coordinates δ x) : Calibrated δ p x (law J) :=
  LinearReadout.calibrated (linear_profile h) δ p x hx

theorem maxwell (h : E102 J) : response J = candidate1 1 (-1) :=
  LinearReadout.maxwell (linear_profile h)

theorem order (h : E102 J) : PhysicalInputs.VectorEquation (response J) 1 (-1) 0 := by
  intro k A i
  rw [maxwell h]
  simp

variable {M g b d u v : ℝ}

/-- One bound on the trial energies suffices, whether obtained directly,
from approximate comparisons at a fixed generator, or by repeatability. -/
theorem trial_floor (floor : A24 (fun _ : Unit => range (energy M g b d u v))) :
    ∃ L, PremiseLinks.EnergyFloor (range (energy M g b d u v)) L := by
  obtain ⟨L,h⟩ := floor ()
  exact ⟨L,fun _ hx => h hx⟩

/-- The local equation and the energy test concern different experiments.
The static light mode still requires a zero light mass. The heavy mass
may have either sign or be zero. -/
theorem two_derivative_electromagnetism (h : E102 J)
    (floor : A24 (fun _ : Unit => range (energy M g b d u v))) :
    PhysicalInputs.VectorEquation (response J) 1 (-1) 0 ∧
    (∀ (R : Type) [CommRing R] [Algebra ℝ R] (δ : Fin 4 → Derivation ℝ R R)
      (p : R →ₐ[ℝ] ℝ) (x : Fin 4 → R), Coordinates δ x → Calibrated δ p x (law J)) ∧
    b = -1 ∧ d = -g ∧ v = 0 ∧ 0 ≤ u ∧ g^2 ≤ 1 ∧ (lightMode M g b d u v ↔ u = 0) := by
  obtain ⟨_,lower⟩ := trial_floor floor
  obtain ⟨hb,hd,hv,hu,hg⟩ := PhotonStability.restrictions lower
  exact ⟨order h,fun _ _ _ => calibrated h,hb,hd,hv,hu,hg,massless_iff⟩

/-- The derivative readout realizes the shrinking-face rule. -/
theorem derivative_flux : E102 derivativeProbe := by
  intro F _ _ diff b
  exact flux_limit diff b

theorem example_trials (u : ℝ) (hu : 0 ≤ u) :
    (∃ J, E102 J) ∧ A24 (fun _ : Unit => range (energy 1 0 (-1) (-0) u 0)) :=
  ⟨⟨_,derivative_flux⟩,fun _ => ⟨0,fun e he =>
    PhotonStability.suffices_for_floor (g := 0) 1 hu (by norm_num) e he⟩⟩
end VectorReadings
end
end Theory
