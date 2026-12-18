import math.LatticeQED

/-!
# Gauge sectors and charge conservation in lattice electrodynamics

The graph and couplings are arbitrary. Fields are algebraic flux
coefficients. The time derivative here is the Heisenberg derivation,
so the argument also applies before choosing a topology for the states.
-/

namespace Theory.LatticeGauge
noncomputable section
open OneParticle QuantumField Complex
open scoped ComplexConjugate

variable {V E P W : Type*} [DecidableEq V] [Fintype E]

/-- Each magnetic term raises the flux around a closed loop or reverses
that change. Edge weights in a loop can be arbitrary integers. -/
structure Couplings (G : FluxGraph V E) (P : Type*) where
  electric : ℝ
  mass : V → ℝ
  hop : E → ℂ
  magnetic : P → ℂ
  cycle : P → E → ℤ
  closed : ∀ p, G.boundary (cycle p) = 0

namespace Couplings
variable {G : FluxGraph V E} (C : Couplings G P)
  [AddCommGroup W] [Module ℂ W] (D : Modes V W)

def fieldEnergy (a : E → ℤ) : ℝ := C.electric * ∑ e, (a e : ℝ)^2

def magneticTerm (p : P) : Module.End ℂ (State E W) :=
  C.magnetic p • dress (C.cycle p) 1 + conj (C.magnetic p) • dress (-C.cycle p) 1

theorem reverse_closed (p : P) : G.boundary (-C.cycle p) = 0 := by
  rw [← zero_sub, G.boundary_sub, C.closed, G.boundary_zero, sub_zero]

variable [DecidableEq E] [Fintype V] [Fintype P]

def H : Module.End ℂ (State E W) :=
  diag (fun a => (C.fieldEnergy a : ℂ)) +
    (∑ x, (C.mass x : ℂ) • density D x) +
    (∑ p, C.magneticTerm p) + ∑ e, kinetic D G (C.hop e) e

omit [Fintype V] [Fintype P] in
def J (e : E) := current D G (C.hop e) e

/-- Discrete continuity derived from the full interacting Hamiltonian. -/
theorem continuity (h : D.CurrentLaw) (x : V) :
    rate (C.H D) (density D x) = G.boundary (C.J D) x := by
  simp only [H, magneticTerm, rate_add, rate_sum, rate_smul,
    rate_zero (diag_density D _ x), rate_zero (mass_density D h x _),
    rate_zero (loop_density D _ x), smul_zero, add_zero, Finset.sum_const_zero, zero_add,
    edge_balance D G h, J, FluxGraph.boundary]

/-- A lattice Maxwell equation in divergence form. Magnetic terms can
change individual electric fluxes but contribute no net source. -/
theorem electric_rate (h : D.CurrentLaw) (x : V) :
    rate (C.H D) (flux G x) = G.boundary (C.J D) x := by
  have hd : rate (diag (fun a => (C.fieldEnergy a : ℂ)) : Module.End ℂ (State E W))
      (flux G x) = 0 := rate_zero (diag_commute _ _)
  simp only [H, magneticTerm, rate_add, rate_sum, rate_smul, hd,
    rate_zero (mass_flux D G x _), rate_zero (loop_flux (W := W) G _ (C.closed _) x),
    rate_zero (loop_flux (W := W) G _ (C.reverse_closed _) x),
    smul_zero, add_zero, Finset.sum_const_zero, zero_add,
    edge_flux D G h, edge_balance D G h, J, FluxGraph.boundary]

theorem invariant (h : D.CurrentLaw) (x : V) : Commute (gauss D G x) (C.H D) := by
  have eq := (C.electric_rate D h x).trans (C.continuity D h x).symm
  unfold rate at eq
  have he := smul_right_injective _ I_ne_zero eq
  show _ * _ = _ * _
  unfold gauss
  rw [sub_mul, mul_sub]
  apply sub_eq_zero.mp
  rw [sub_sub_sub_comm, ← neg_sub (C.H D * flux G x), he, neg_sub, sub_self]

/-- Static charges remain fixed in each superselection sector. -/
theorem sector (h : D.CurrentLaw) (q : V → ℂ) (ψ : State E W)
    (hq : ∀ x, gauss D G x ψ = q x • ψ) (x : V) :
    gauss D G x (C.H D ψ) = q x • C.H D ψ := by
  rw [← Module.End.mul_apply, (C.invariant D h x).eq, Module.End.mul_apply, hq, map_smul]

theorem charge (h : D.CurrentLaw) : (∑ x, rate (C.H D) (density D x)) = 0 := by
  simp_rw [C.continuity D h]
  exact G.total _

theorem region (h : D.CurrentLaw) (S : Finset V) :
    ∑ x ∈ S, rate (C.H D) (density D x) =
      ∑ e, ((if G.dst e ∈ S then C.J D e else 0) - (if G.src e ∈ S then C.J D e else 0)) := by
  simp_rw [C.continuity D h]
  exact G.cut _ _

end Couplings
end
end Theory.LatticeGauge
