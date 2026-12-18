import math.DressedParticle

/-!
# Eliminating electric flux without replacing the gauge Hamiltonian

On a tree there are no circulating integer fluxes. The occupied site
and a fixed reference charge therefore determine every link flux.
The resulting one-particle Hamiltonian has a diagonal string energy
and off-diagonal hopping. Both terms are restrictions of the field
operators on the original coefficient space.
-/

namespace Theory.LatticeGauge
noncomputable section
open OneParticle Matrix
open scoped ComplexConjugate

variable {V E W : Type*} [DecidableEq V] [Fintype E] {G : FluxGraph V E}

/-- A rooted graph with integer paths to all sites and no integer cycles. -/
structure Strings (G : FluxGraph V E) where
  root : V
  b : V → E → ℤ
  path : ∀ i x, G.boundary (b i) x = change x i root
  unique : Function.Injective (G.boundary (R := ℤ))

namespace Strings
variable (T : Strings G)

theorem at_root : T.b T.root = 0 := by
  apply T.unique
  funext x
  rw [T.path, G.boundary_zero]
  simp [change]

variable [DecidableEq E]

theorem along (e : E) : T.b (G.src e) + Pi.single e 1 = T.b (G.dst e) := by
  apply T.unique
  funext x
  rw [G.boundary_add, Pi.add_apply, T.path, G.boundary_single, T.path]
  unfold change
  abel

theorem back (e : E) : T.b (G.dst e) + -(Pi.single e 1) = T.b (G.src e) := by
  rw [← T.along, add_neg_cancel_right]

variable (C : Couplings G Empty) [Fintype V] [AddCommGroup W] [Module ℂ W] (D : Modes V W)

def singleParticle : Matrix V V ℂ :=
  diagonal (fun i => (C.fieldEnergy (T.b i) : ℂ)) +
    diagonal (fun i => (C.mass i : ℂ)) +
    ∑ e, (single (G.dst e) (G.src e) (C.hop e) + single (G.src e) (G.dst e) (conj (C.hop e)))

omit [DecidableEq E] [Fintype V] in
theorem hermitian : T.singleParticle C = (T.singleParticle C)ᴴ := by
  have dh (w : V → ℝ) :
      (diagonal (fun i => (w i : ℂ)))ᴴ = diagonal (fun i => (w i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [h, Ne.symm h]
  simp only [singleParticle, conjTranspose_add, dh, conjTranspose_sum, conjTranspose_single,
    Complex.star_def, starRingEnd_self_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

omit [DecidableEq E] in
theorem onsite (v : V → ℂ) :
    (∑ i, (C.mass i : ℂ) • density D i) (embed D T.b v) =
      embed D T.b (diagonal (fun i => (C.mass i : ℂ)) *ᵥ v) := by
  rw [LinearMap.sum_apply]
  change _ = ∑ i, (diagonal (fun i => (C.mass i : ℂ)) *ᵥ v) i • ket D i (T.b i)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, mulVec_diagonal]
  change (C.mass i : ℂ) • line D i i 0 (embed D T.b v) = _
  rw [line_embed, add_zero, smul_smul]

omit [DecidableEq E] in
theorem electric (v : V → ℂ) :
    diag (fun a => (C.fieldEnergy a : ℂ)) (embed D T.b v) =
      embed D T.b (diagonal (fun i => (C.fieldEnergy (T.b i) : ℂ)) *ᵥ v) := by
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    diagonal_ket, mulVec_diagonal, smul_smul, mul_comm]

theorem transport (v : V → ℂ) (e : E) :
    kinetic D G (C.hop e) e (embed D T.b v) = embed D T.b
      ((single (G.dst e) (G.src e) (C.hop e) + single (G.src e) (G.dst e) (conj (C.hop e))) *ᵥ v) := by
  simp only [kinetic, forward, backward, LinearMap.add_apply, LinearMap.smul_apply,
    line_embed, T.along, T.back, add_mulVec, map_add, single_mulVec_eq, map_smul,
    embed_single, one_smul, smul_smul]

/-- Exact intertwining for every vector. The magnetic sum is empty on
this graph. Neither an expectation nor a truncation is taken. -/
theorem restriction (v : V → ℂ) :
    C.H D (embed D T.b v) = embed D T.b (T.singleParticle C *ᵥ v) := by
  unfold Couplings.H singleParticle
  have loops : (∑ p, C.magneticTerm p : Module.End ℂ (State E W)) = 0 := by simp
  rw [loops, add_zero, LinearMap.add_apply, LinearMap.add_apply, T.onsite,
    T.electric, add_mulVec, add_mulVec, map_add, map_add, sum_mulVec, map_sum,
    LinearMap.sum_apply]
  simp only [T.transport]

end Strings
end
end Theory.LatticeGauge
