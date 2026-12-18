import math.ModeCurrents
import math.ClockHamiltonian
import math.SchrodingerMath

/-!
# One clock and two quantum fields

The matrix Hamiltonian obtained from stationary measurable readings acts on
the whole current algebra, both for polynomial bosons and exterior-algebra
fermions. Scalar tests suffice to differentiate algebraic observables. This
avoids a boundedness assumption on creation operators.
-/

namespace Theory
open Matrix QuantumField OneParticle SchrodingerMath
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace SchrodingerMath
variable {M V : Type*} [Fintype M] [AddCommGroup V] [Module ℂ V]
  {H : Matrix M M ℂ}

/-- A weak Schrödinger equation survives a linear intertwiner, even
when the target space has no preferred norm. -/
theorem intertwine_wave (J : (M → ℂ) →ₗ[ℂ] V) (K : Module.End ℂ V)
    (action : ∀ u, K (J u) = J (H *ᵥ u)) {w : ℝ → M → ℂ} (t : ℝ)
    (hd : HasDerivAt w (-(Complex.I • (H *ᵥ w t))) t) (f : V →ₗ[ℂ] ℂ) :
    HasDerivAt (fun u => f (J (w u))) (f (-(Complex.I • K (J (w t))))) t := by
  let L := (f.comp J).toContinuousLinearMap.restrictScalars ℝ
  refine (L.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
  change f (J _) = _
  rw [map_neg, map_smul, action]

theorem matrix_wave [DecidableEq M] (H : Matrix M M ℂ) (v : M → ℂ) (t : ℝ) :
    HasDerivAt (fun s => propagator H s *ᵥ v)
      (-(Complex.I • (H *ᵥ (propagator H t *ᵥ v)))) t := by
  let L : Matrix M M ℂ →ₗ[ℂ] (M → ℂ) := (Matrix.mulVecBilin ℂ ℂ).flip v
  rw [← smul_mulVec, ← neg_mulVec, mulVec_mulVec]
  exact (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    ((solves_exp H).2 t)

end SchrodingerMath

namespace OneParticle.Modes
variable {M V : Type*} [DecidableEq M] [Fintype M] [AddCommGroup V] [Module ℂ V]
  {D : Modes M V} {H : Matrix M M ℂ}

/-- Conjugation of the coefficient matrix solves the Heisenberg equation
of the lifted Hamiltonian on every occupation sector. -/
theorem CurrentLaw.heisenberg (h : D.CurrentLaw) {W : ℝ → Matrix M M ℂ}
    (sol : Solves H W) (A : Matrix M M ℂ) (f : Module.End ℂ V →ₗ[ℂ] ℂ) (t : ℝ) :
    HasDerivAt (fun u => f (D.lift (W (-u) * A * W u)))
      (f (rate (D.lift H) (D.lift (W (-t) * A * W t)))) t := by
  rw [(solves_iff H W).mp sol]
  have flip (u : ℝ) : propagator (-H) u = propagator H (-u) := by
    simp [propagator]
  have eq : Conjugates (-H) A (fun u => propagator H (-u) * A * propagator H u) := by
    rw [von_neumann]
    funext u
    simp only [transport, flip, neg_neg]
  let L := (f.comp D.lift).toContinuousLinearMap.restrictScalars ℝ
  have hd := L.hasFDerivAt.comp_hasDerivAt t (eq.2 t)
  refine hd.congr_deriv ?_
  change f (D.lift _) = _
  rw [neg_mul, mul_neg, neg_sub_neg, ← neg_sub, smul_neg, neg_neg, map_smul,
    rate, h.lift_bracket]

/-- An arbitrary matrix element of the embedded one-particle wave.
Here the initial vector is arbitrary and the generator is the full lift. -/
theorem wave (D : Modes M V) {w : ℝ → M → ℂ} (t : ℝ)
    (hd : HasDerivAt w (-(Complex.I • (H *ᵥ w t))) t) (f : V →ₗ[ℂ] ℂ) :
    HasDerivAt (fun u => f (D.one (w u)))
      (f (-(Complex.I • D.lift H (D.one (w t))))) t := by
  exact intertwine_wave D.one (D.lift H) (D.lift_apply H) t hd f

end OneParticle.Modes

open ModelOperations KadisonWigner StateCount QuantumTheory Clock PartOnePremises
namespace Clock
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : Operations V}
  {N : ℕ} {D : ℝ → O.changesˣ}
variable {C : V →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ} {W : ℝ → Matrix (Fin N) (Fin N) ℂ}
  {H : Matrix (Fin N) (Fin N) ℂ}

/-- Identify the same solution in the initial value and clock formulations. -/
theorem Solution.solves (s : Solution (N := N) O D C W H) : Solves H W := by
  have g : GroupCurve W := ⟨s.group, s.unitary, s.continuous.continuousAt⟩
  refine ⟨g.zero, fun t => ?_⟩
  let L : (Fin N → Fin N → ℂ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  have h : HasDerivAt (fun u i j => W u i j) (fun i j => (-(Complex.I • H) * W t) i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (s.equation t i)
  exact L.hasFDerivAt.comp_hasDerivAt t h

end Clock

namespace FiniteData
/-- Recover a single Hamiltonian which governs both statistics, without a
second time parameter or an independent equation of motion for the field. -/
theorem currents_of_readings {F : ℕ → System.{0}} (O : Family F) {N : ℕ}
    (hn : 1 ≤ N) (model : Reconstructed O N) (D : ℝ → (O N).changesˣ)
    (shift : TimeShift (interval D))
    (panel : FiniteReadings (O N) (fun t => operator (O N) (interval D 0 t))) :
    ∃ C W H, Solution (N := N) (O N) D C W H ∧
      ∀ (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ),
      (∀ f : Module.End ℂ (Fock (Fin N)) →ₗ[ℂ] ℂ,
        let B := (boson (Fin N)).lift
        HasDerivAt (fun u => f (B (W (-u) * A * W u)))
          (f (rate (B H) (B (W (-t) * A * W t)))) t) ∧
      (∀ f : Module.End ℂ (FermiSpace (Fin N)) →ₗ[ℂ] ℂ,
        let B := (fermion (Fin N)).lift
        HasDerivAt (fun u => f (B (W (-u) * A * W u)))
          (f (rate (B H) (B (W (-t) * A * W t)))) t) := by
  obtain ⟨C,W,H,s⟩ := schrodinger_of_readings O hn model D shift panel
  exact ⟨C,W,H,s,fun A t =>
    ⟨fun f => (Modes.boson_current _).heisenberg s.solves A f t,
     fun f => (Modes.fermion_current _).heisenberg s.solves A f t⟩⟩
end FiniteData

end
end Theory
