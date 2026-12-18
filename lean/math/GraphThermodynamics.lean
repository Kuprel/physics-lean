import math.GraphFlux
import math.BoltzmannCurrent

/-!
# A reversible network as a gas with a spectator

A one-body transition is a binary collision whose second participant
does not change. Give that participant unit activity. The edge dissipation
is then exactly the production term of the Boltzmann collision operator.
The same boundary map that counts electric flux gives the balance law.
-/

namespace Theory.FluxGraph
noncomputable section
open Real BoltzmannCurrent BoltzmannCollision

variable {V E : Type*} (G : FluxGraph V E)

def spectator (u : V → ℝ) : Option V → ℝ
  | none => 1
  | some x => u x

def exchange (e : E) : Channel (Option V) :=
  ((some (G.src e),none),(some (G.dst e),none))

def dissipation (u : V → ℝ) (e : E) :=
  G.grad (fun x => log (u x)) e * G.grad u e

theorem collision_formula (u : V → ℝ) (e : E) :
    G.dissipation u e = BoltzmannCollision.production (spectator u) (G.exchange e) := by
  simp [dissipation, grad, BoltzmannCollision.production, exchange, pair, spectator]
  ring

theorem dissipation_sign (u : V → ℝ) (hu : ∀ x, 0 < u x) (e : E) :
    0 ≤ G.dissipation u e ∧ (G.dissipation u e = 0 ↔ u (G.src e) = u (G.dst e)) := by
  have pos : ∀ x, 0 < spectator u x := by
    rintro (_|x)
    · exact zero_lt_one
    · exact hu x
  rw [G.collision_formula]
  simpa only [exchange, pair, spectator, mul_one] using
    BoltzmannCollision.dissipation pos (G.exchange e)

def diffusion (w : E → ℝ) (u : V → ℝ) (e : E) := -(w e * G.grad u e)

variable [Fintype E] [Fintype V] [DecidableEq V]

/-- The local balance fixes the rate of every weighted sum. -/
theorem moment_rate (p : ℝ → V → ℝ) (a : E → ℝ) (t : ℝ)
    (h : ∀ x, HasDerivAt (fun s => p s x) (G.boundary a x) t) (φ : V → ℝ) :
    HasDerivAt (fun s => ∑ x, φ x * p s x) (∑ e, G.grad φ e * a e) t := by
  rw [← G.work]
  exact HasDerivAt.fun_sum fun i _ => (h i).const_mul _

theorem mass_rate (p : ℝ → V → ℝ) (a : E → ℝ) (t : ℝ)
    (h : ∀ x, HasDerivAt (fun s => p s x) (G.boundary a x) t) :
    HasDerivAt (fun s => ∑ x, p s x) 0 t := by
  rw [← G.total a]
  exact HasDerivAt.fun_sum fun i _ => h i

/-- Half the squared norm loses exactly the Dirichlet energy. -/
theorem heat_rate (p : ℝ → V → ℝ) (t : ℝ)
    (h : ∀ x, HasDerivAt (fun s => p s x) (-G.laplace (p t) x) t) :
    HasDerivAt (fun s => ∑ x, (p s x)^2 / 2) (-(∑ e, (G.grad (p t) e)^2)) t := by
  rw [← G.energy, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine (((h i).pow 2).div_const 2).congr_deriv ?_
  ring

def entropyRelative (ρ p : V → ℝ) := ∑ x, ρ x * BoltzmannCurrent.entropy (p x / ρ x)

/-- The entropy production formula for arbitrary positive reference
weights ρ. At fixed mass this is minus the rate of relative entropy. -/
theorem entropy_rate (p : ℝ → V → ℝ) (ρ : V → ℝ) (w : E → ℝ) (t : ℝ)
    (hρ : ∀ x, 0 < ρ x) (hp : ∀ x, 0 < p t x)
    (h : ∀ x, HasDerivAt (fun s => p s x)
      (G.boundary (G.diffusion w (p t / ρ)) x) t) :
    HasDerivAt (fun s => entropyRelative ρ (p s))
      (∑ e, w e * G.dissipation (p t / ρ) e) t := by
  let u := p t / ρ
  let a := G.diffusion w u
  have ht : HasDerivAt (fun s => entropyRelative ρ (p s))
      (∑ x, -log (u x) * G.boundary a x) t := by
    unfold entropyRelative
    refine HasDerivAt.fun_sum fun x _ => ?_
    refine ((chain ((h x).div_const (ρ x)) (div_pos (hp x) (hρ x))).const_mul (ρ x)).congr_deriv ?_
    dsimp [a,u]
    field_simp [(hρ x).ne']
  refine ht.congr_deriv ?_
  rw [G.work (fun x => -log (u x)) a]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold a dissipation diffusion grad u
  ring

omit [Fintype V] [DecidableEq V] in
theorem equilibrium (w : E → ℝ) (hw : ∀ e, 0 < w e) (u : V → ℝ) (hu : ∀ x, 0 < u x) :
    0 ≤ ∑ e, w e * G.dissipation u e ∧
    ((∑ e, w e * G.dissipation u e) = 0 ↔ ∀ e, u (G.src e) = u (G.dst e)) := by
  have nn (e : E) (_ : e ∈ Finset.univ) :=
    mul_nonneg (hw e).le (G.dissipation_sign u hu e).1
  refine ⟨Finset.sum_nonneg nn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg nn]
  simp [(hw _).ne', (G.dissipation_sign u hu _).2]

end
end Theory.FluxGraph
