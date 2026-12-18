import math.ElectricStrings
import math.ModeEvolution

/-!
# Exact charged-particle dynamics on a tree

The finite matrix exponential gives a genuine solution inside the original
algebraic field space. Every linear test of the state satisfies the weak
Schrödinger equation. This does not assert existence for arbitrary states
in the unbounded flux space.
-/

namespace Theory.LatticeGauge.Strings
noncomputable section
open OneParticle Matrix SchrodingerMath
open scoped Matrix.Norms.L2Operator

section Star
variable {M : Type*} [DecidableEq M] [Fintype M]

/-- Any finite number of leaves, including the two-site case. -/
def starGraph (M : Type*) : FluxGraph (Option M) M := ⟨fun _ => none, some⟩

theorem at_leaf (a : M → ℤ) (e : M) : (starGraph M).boundary a (some e) = a e := by
  simp [FluxGraph.boundary, starGraph]

def radial (M : Type*) [DecidableEq M] [Fintype M] : Strings (starGraph M) where
  root := none
  b i := match i with
    | none => 0
    | some e => Pi.single e 1
  path i x := by
    cases i with
    | none => simp [change]
    | some e => exact (starGraph M).boundary_single e 1 x
  unique := by
    intro a b h
    funext e
    simpa only [at_leaf] using congrFun h (some e)

end Star

variable {V E W : Type*} [DecidableEq V] [Fintype E] {G : FluxGraph V E}
  (T : Strings G) (C : Couplings G Empty) [Fintype V]
  [AddCommGroup W] [Module ℂ W] (D : Modes V W)

/-- Time evolution is unitary in the coordinates recovered by reading
the matter amplitudes. -/
theorem unitary : GroupCurve (propagator (T.singleParticle C)) :=
  group_of_selfAdjoint (T.hermitian C).symm

def solution (v : V → ℂ) (t : ℝ) : State E W :=
  embed D T.b (propagator (T.singleParticle C) t *ᵥ v)

theorem initial (v : V → ℂ) : T.solution C D v 0 = embed D T.b v := by
  simp [solution,(solves_exp _).1]

theorem fixed_charge (v : V → ℂ) (x : V) (t : ℝ) :
    gauss D G x (T.solution C D v t) =
      (if x = T.root then (-1 : ℂ) else 0) • T.solution C D v t :=
  gauss_embed D G _ _ T.path _ x

/-- No nonzero initial vector evolves to zero. -/
theorem faithful (t : ℝ) : Function.Injective (fun v => T.solution C D v t) := by
  intro u v h
  have h' := embed_faithful D T.b h
  have r := congrArg (fun w => propagator (T.singleParticle C) (-t) *ᵥ w) h'
  simpa [mulVec_mulVec, show propagator (T.singleParticle C) (-t) *
    propagator (T.singleParticle C) t = 1 by simpa using inverse (T.singleParticle C) (-t)] using r

/-- The Hamiltonian in this equation acts on all fluxes and all matter
occupation numbers. It is the one used for the local continuity law. -/
theorem schrodinger [DecidableEq E] (v : V → ℂ) (t : ℝ) (f : State E W →ₗ[ℂ] ℂ) :
    HasDerivAt (fun s => f (T.solution C D v s))
      (f (-(Complex.I • C.H D (T.solution C D v t)))) t :=
  intertwine_wave (embed D T.b) (C.H D) (T.restriction C D) t
    (matrix_wave (T.singleParticle C) v t) f

end
end Theory.LatticeGauge.Strings
