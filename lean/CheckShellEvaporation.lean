import FromAxioms.ShellEvaporation
import UnsolvedTargets

/-!
See ShellEvaporation.md for the build commands. These checks concern the
finite benchmark. CheckEvaporationProblem.lean treats the collapse target.
-/

open FromAxioms ShellEvaporation Matrix

theorem shell_evaporation_target {G ℏ : ℝ} (hG : 0 < G) (hh : 0 < ℏ) :
    UnsolvedTargets.evaporation finalDim (maxEntropy G ℏ) (err G ℏ) :=
  evaporation hG hh

namespace PacketComparison

variable {d n : ℕ}

/-- Measure the logical label and forget the result before emission. -/
noncomputable def dephase (ρ : Matrix (Fin d) (Fin d) ℂ) := diagonal ρ.diag

/-- All the small radiation marginals are insensitive to this measurement. -/
theorem same_marginals (G ℏ : ℝ) (s : Finset (Fin n)) (hs : 2 * s.card < n)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (ht : ρ.trace = 1) :
    let V := output G ℏ d n
    PacketCode.marginal s (V * dephase ρ * Vᴴ) = PacketCode.marginal s (V * ρ * Vᴴ) := by
  have hd : (dephase ρ).trace = 1 := by simpa [dephase, trace] using ht
  exact (small_marginal G ℏ d s hs _ hd).trans (small_marginal G ℏ d s hs _ ht).symm

/-- A lost off-diagonal matrix unit rules out every isometric implementation. -/
theorem no_isometry {R : Type} [Fintype R] (hd : 2 ≤ d) (V : Matrix R (Fin d) ℂ) :
    ¬ ∃ W : Matrix R (Fin d) ℂ, Wᴴ * W = 1 ∧
      ∀ ρ : Matrix (Fin d) (Fin d) ℂ, V * dephase ρ * Vᴴ = W * ρ * Wᴴ := by
  rintro ⟨W, hw, h⟩
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let X := single i j (1 : ℂ)
  have hz : dephase X = 0 := by
    have hz' : X.diag = 0 := by
      funext k
      simp only [diag_apply, X, single_apply, Pi.zero_apply]
      exact if_neg fun h => hij (h.1.trans h.2.symm)
    simp [dephase, hz']
  have hx := congrArg (fun Y : Matrix R R ℂ => Wᴴ * Y * W) (h X)
  change Wᴴ * (V * dephase X * Vᴴ) * W = Wᴴ * (W * X * Wᴴ) * W at hx
  rw [hz, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hw, one_mul, Matrix.mul_assoc, hw, mul_one] at hx
  simpa [X] using congrArg (fun Y => Y i j) hx

end PacketComparison

#print axioms shell_evaporation_target
#print axioms PacketComparison.same_marginals
#print axioms PacketComparison.no_isometry
#print axioms unitary_evaporation
#print axioms small_marginal
#print axioms thermal
#print axioms FromAxioms.PacketEmission.step_laws
#print axioms FromAxioms.RadiationState.pure_output
