import math.LatticeGauge

/-!
# The local continuity equation of a lattice gauge Hamiltonian

Electric energy, mass, magnetic loops and transport act on the same
electric-flux coefficients. The matter current follows by commutation.
The electric divergence has the same rate, so evolution preserves every
Gauss sector, including nonzero static background charge.
-/

namespace Theory.LatticeGauge
noncomputable section
open OneParticle QuantumField Complex
open scoped ComplexConjugate

variable {V E W : Type*} [DecidableEq V] [AddCommGroup W] [Module ℂ W]
  (D : Modes V W) (G : FluxGraph V E)

section Rates
variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem rate_add (A B X : R) : rate (A+B) X = rate A X + rate B X := by
  simp only [rate_eq, map_add, smul_add]

theorem rate_sum {M : Type*} [Fintype M] (A : M → R) (X : R) :
    rate (∑ i, A i) X = ∑ i, rate (A i) X := by
  simp only [rate_eq, map_sum, Finset.smul_sum]

theorem rate_smul (c : ℂ) (A X : R) : rate (c • A) X = c • rate A X := by
  simp only [rate_eq, map_smul]
  exact smul_comm _ _ _

theorem rate_zero {A X : R} (h : Commute X A) : rate A X = 0 := by
  rw [rate, h.eq, sub_self, smul_zero]

end Rates

theorem diag_density (f : (E → ℤ) → ℂ) (x : V) :
    Commute (density D x) (diag f : Module.End ℂ (State E W)) := by
  show _ * _ = _ * _
  ext ψ a
  simp [density, Module.End.mul_apply]

theorem loop_density (b : E → ℤ) (x : V) :
    Commute (density D x) (dress b (1 : Module.End ℂ W)) := by
  show _ * _ = _ * _
  rw [density, dress_mul, dress_mul, one_mul, mul_one, zero_add, add_zero]

theorem mass_density (h : D.CurrentLaw) (x y : V) :
    Commute (density D x : Module.End ℂ (State E W)) (density D y) := by
  apply sub_eq_zero.mp
  change _ * line D y y 0 - line D y y 0 * _ = _
  rw [density_bracket D h]
  simp [change]

variable [Fintype E]

theorem loop_flux (b : E → ℤ) (closed : G.boundary b = 0) (x : V) :
    Commute (flux G x) (dress b (1 : Module.End ℂ W)) := by
  apply sub_eq_zero.mp
  rw [flux_bracket, closed]
  simp

theorem mass_flux (x y : V) :
    Commute (flux G x : Module.End ℂ (State E W)) (density D y) := by
  apply sub_eq_zero.mp
  rw [density, flux_bracket]
  simp

variable [DecidableEq E]

def forward (e : E) := line D (G.dst e) (G.src e) (Pi.single e 1)
def backward (e : E) := line D (G.src e) (G.dst e) (-(Pi.single e 1))

def kinetic (c : ℂ) (e : E) :=
  c • forward D G e + conj c • backward D G e

def current (c : ℂ) (e : E) :=
  I • (conj c • backward D G e - c • forward D G e)

theorem backward_invariant (h : D.CurrentLaw) (e : E) (x : V) :
    Commute (gauss D G x) (backward D G e) := by
  refine line_invariant D G h _ _ _ (fun v => ?_) x
  rw [← zero_sub, G.boundary_sub, G.boundary_zero, Pi.sub_apply, G.boundary_single]
  unfold change
  simp

omit [Fintype E] in
theorem edge_balance (h : D.CurrentLaw) (x : V) (e : E) (c : ℂ) :
    rate (kinetic D G c e) (density D x) =
      (if x = G.dst e then current D G c e else 0) -
      (if x = G.src e then current D G c e else 0) := by
  rw [kinetic, rate_add, rate_smul, rate_smul, rate, rate]
  unfold current forward backward
  rw [← neg_sub (density D x * _), density_bracket D h,
    ← neg_sub (density D x * _), density_bracket D h]
  unfold change
  split_ifs <;>
    simp [smul_smul, sub_eq_add_neg, neg_smul, mul_comm I c, mul_comm I (conj c), smul_add]
  abel

theorem edge_flux (h : D.CurrentLaw) (x : V) (e : E) (c : ℂ) :
    rate (kinetic D G c e) (flux G x) = rate (kinetic D G c e) (density D x) := by
  have hz : rate (kinetic D G c e) (gauss D G x) = 0 := by
    rw [kinetic, rate_add, rate_smul, rate_smul, forward, rate_zero (link_invariant D G h e x),
      rate_zero (backward_invariant D G h e x), smul_zero, smul_zero, add_zero]
  apply sub_eq_zero.mp
  rw [← hz, gauss, rate, rate, rate, mul_sub, sub_mul, sub_sub_sub_comm]
  simp only [smul_sub]

end
end Theory.LatticeGauge
