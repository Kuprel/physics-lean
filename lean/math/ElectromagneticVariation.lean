import math.CoupledAction
import math.EinsteinGeometry

/-!
# Stationarity and energy transfer for a metric and a gauge potential

Use the same local Maxwell density in both variations. The changes of
the connection are arbitrary. Both boundary terms are explicit. The
remaining matter is represented by its stress and current, which must
obey a force law if both variations vanish in the bulk.
-/

namespace Theory.EinsteinGeometry.Patch
noncomputable section
open Matrix Curvature FirstOrderAction PalatiniVariation CoupledAction

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] (P : Patch n A)
  (s Λ : A) (κ : ℝ) (T : Mat n A) (J U : Fin n → A)

/-- This is a pair of identities of local densities. No boundary conditions
or global convergence of an action integral are required. -/
def extremal : Prop :=
  (∀ B : Mat n A, Bᵀ = B → ∀ Q : Conn n A,
    first P.δ P.connection Q P.g P.inv s B Λ κ T +
      (2 * κ) • metricEM P.g P.inv s B (Maxwell.fieldStrength P.δ U) =
        boundary P.δ Q (s • P.inv)) ∧
  PotentialLaw P.δ P.inv s U J

theorem extremal_iff (hs : IsUnit s) (hv : Volume P.δ P.connection s) (ht : Tᵀ = T) :
    P.extremal s Λ κ T J U ↔
      P.field Λ = κ • (Maxwell.stress P.g P.inv (Maxwell.fieldStrength P.δ U) + T) ∧
      Maxwell.current P.δ P.connection P.inv (Maxwell.fieldStrength P.δ U) = J := by
  have hpot := MaxwellAction.maxwell_iff _ _ _ _ _ P.torsion P.symm P.right P.compatible hs hv U J
  have hmet := coupled_iff _ _ _ _ _ P.commute P.symm P.right P.torsion P.compatible
    hs hv Λ κ (Maxwell.fieldStrength P.δ U) T ht
  unfold extremal PotentialLaw
  rw [hpot, and_congr_left_iff]
  intro _
  rw [add_comm _ T]
  constructor
  · exact fun h => hmet.mp fun B hB => ⟨0, h B hB 0⟩
  · intro h B _ Q
    change einstein P.δ P.connection P.g P.inv + Λ • P.g = _ at h
    rw [combine, bulk_boundary _ _ _ _ _ _ P.right P.torsion P.compatible hv, h, sub_self]
    simp [pair]

theorem extremal_gauge (hs : IsUnit s) (hv : Volume P.δ P.connection s)
    (ht : Tᵀ = T) (χ : A) :
    P.extremal s Λ κ T J (U + Maxwell.grad P.δ χ) ↔ P.extremal s Λ κ T J U := by
  rw [extremal_iff _ _ _ _ _ _ _ hs hv ht, extremal_iff _ _ _ _ _ _ _ hs hv ht,
    Maxwell.gauge_invariant _ P.commute]

/-- The current in the potential variation determines the rate of
momentum transfer between the electromagnetic and matter terms. -/
theorem extremal_balance (hs : IsUnit s) (hv : Volume P.δ P.connection s) (ht : Tᵀ = T)
    (hΛ : ∀ i, P.δ i Λ = 0) (hk : κ ≠ 0) (h : P.extremal s Λ κ T J U) :
    Maxwell.covDiv P.δ P.connection P.inv J = 0 ∧
    ∀ b, P.div T b = -∑ c, ∑ d, J c * P.inv c d * Maxwell.fieldStrength P.δ U b d := by
  obtain ⟨he,hm⟩ := (P.extremal_iff s Λ κ T J U hs hv ht).mp h
  refine ⟨current_conserved _ _ _ _ _ P.commute P.symm P.right P.torsion
    P.compatible hs hv U J h.2, fun b => ?_⟩
  rw [← hm]
  exact Maxwell.lorentz_force_of_potential _ _ _ _ P.commute P.torsion P.symm
    P.right P.compatible U Λ hΛ κ hk T he b

/-- Source-free stress conservation needs no value of the gravitational
coupling, even when the geometry is held fixed. -/
theorem conserved_light (h : Maxwell.current P.δ P.connection P.inv
    (Maxwell.fieldStrength P.δ U) = 0) :
    P.div (Maxwell.stress P.g P.inv (Maxwell.fieldStrength P.δ U)) = 0 := by
  funext i
  rw [div, Maxwell.stress_divergence_of_potential _ _ _ _ P.commute P.torsion
    P.symm P.right P.compatible, h]
  simp

end
end Theory.EinsteinGeometry.Patch
