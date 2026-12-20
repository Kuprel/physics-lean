import math.TraceDuality
import math.TraceSqueeze
import math.SqueezeScattering

/-!
# The direct quadratic source dictionary

The two functionals are defined from their respective field graphs
and time generators by the incoming vacuum problem. They agree for
every smooth compactly supported complex pulse on the time axis.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open Squeezing FieldGraph HamiltonianDictionary
open scoped InnerProductSpace

variable {n : ℕ} [NeZero n] (h : 2 ≤ n)

theorem matrix_realized :
    Realized (matrixFlow n) (field matrixState (up h)).graph (field matrixState (down h)).graph
      (empty n) := by
  rw [← matrix_start h]
  exact (matrix_ladder h).realized (matrix_spacing h)

theorem particle_realized :
    Realized (particleFlow n) (field particleState (up h)).graph (field particleState (down h)).graph
      (filled n) := by
  rw [← particle_start h]
  exact (particle_ladder h).realized (particle_spacing h)

def matrixPulse := functional (matrix_realized h)
def particlePulse := functional (particle_realized h)

theorem matrix_response {J : Pulse} {a b : ℝ} (c : Covers J a b) :
    matrixPulse h J = factor (adjointDim n) (interaction J.val) a b := by
  apply (functional_spec (matrix_realized h) J).unique _ (matrix_ladder h).toAdjoints
  rw [← matrix_start h]
  exact (matrix_ladder h).scatters (matrix_spacing h) c

theorem particle_response {J : Pulse} {a b : ℝ} (c : Covers J a b) :
    particlePulse h J = factor (adjointDim n) (interaction J.val) a b := by
  apply (functional_spec (particle_realized h) J).unique _ (particle_ladder h).toAdjoints
  rw [← particle_start h]
  exact (particle_ladder h).scatters (particle_spacing h) c

theorem pulse_match (J : Pulse) : matrixPulse h J = particlePulse h J := by
  obtain ⟨_,_,_,c⟩ := covers J
  rw [matrix_response h c, particle_response h c]

theorem pulse_zero : matrixPulse h silent = 1 ∧ particlePulse h silent = 1 := by
  rw [← pulse_match h, matrix_response h (a := 0) (b := 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    factor_initial]
  exact ⟨rfl,rfl⟩

theorem pulse_duality :
    CyclicDictionary.Duality (empty n) (filled n) (action (matrixFlow n)) (action (particleFlow n))
      (probe matrixState) (probe particleState) (matrixPulse h) (particlePulse h) :=
  ⟨unitary n, vacuum_map n, time, (dictionary n).2, pulse_match h⟩

theorem driven_states {J : Pulse} {ψ : ℝ → MatrixSpace n} {φ : ℝ → ParticleSpace n}
    (m : Incoming (matrixFlow n) (field matrixState (up h)).graph (field matrixState (down h)).graph
      (empty n) J ψ)
    (p : Incoming (particleFlow n) (field particleState (up h)).graph
      (field particleState (down h)).graph (filled n) J φ) (t : ℝ) :
    unitary n (ψ t) = φ t := by
  have e : Incoming (particleFlow n) (field particleState (up h)).graph
      (field particleState (down h)).graph (filled n) J (fun s => unitary n (ψ s)) := by
    refine ⟨fun s => ?_, m.2.mono (fun _ hs => (congrArg (unitary n) hs).trans (vacuum_map n))⟩
    obtain ⟨u,x,y,hu,hx,hy,g⟩ := m.1 s
    refine ⟨_, _, _, (generators n _ _).mp hu, ((implements n).1.2 _ _ _).mp hx,
      ((implements n).1.2 _ _ _).mp hy, ?_⟩
    have a := (((unitary n).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
      (x := ψ s)).comp_hasDerivAt s g
    apply a.congr_deriv
    change unitary n _ = _
    rw [map_smul, map_add, map_add, map_smul, map_smul]
  exact congrFun (e.unique p (particle_ladder h).toAdjoints) t

end
end Theory.MatrixOscillator
