import Mathlib
import math.Irreducible

/-!
# Discrete flux, work and electrostatic energy

Orient each edge once. Its boundary is positive at arrival. The same
incidence map acts on integer electric fluxes, real network currents and
complex amplitudes. Loops, parallel edges and isolated sites are allowed.
-/

namespace Theory
noncomputable section

structure FluxGraph (V E : Type*) where
  src : E → V
  dst : E → V

namespace FluxGraph
variable {V E : Type*} (G : FluxGraph V E)

def grad {R : Type*} [Sub R] (φ : V → R) (e : E) := φ (G.dst e) - φ (G.src e)

variable [DecidableEq V] [Fintype E] {R : Type*} [AddCommGroup R]

def boundary (a : E → R) (x : V) : R :=
  ∑ e, ((if x = G.dst e then a e else 0) - (if x = G.src e then a e else 0))

@[simp] theorem boundary_zero : G.boundary (0 : E → R) = 0 := by
  funext x
  simp [boundary]

theorem boundary_add (a b : E → R) : G.boundary (a + b) = G.boundary a + G.boundary b := by
  funext x
  simp only [boundary, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> abel

theorem boundary_sub (a b : E → R) : G.boundary (a - b) = G.boundary a - G.boundary b := by
  funext x
  simp only [boundary, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> abel

theorem boundary_single [DecidableEq E] (e : E) (r : R) (x : V) :
    G.boundary (Pi.single e r) x =
    (if x = G.dst e then r else 0) - (if x = G.src e then r else 0) := by
  unfold boundary
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

variable [Fintype V]

theorem total (a : E → R) : ∑ x, G.boundary a x = 0 := by
  unfold boundary
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib]

omit [Fintype V] in
/-- A finite divergence theorem. Currents internal to a region cancel. -/
theorem cut (a : E → R) (S : Finset V) :
    ∑ x ∈ S, G.boundary a x =
      ∑ e, ((if G.dst e ∈ S then a e else 0) - (if G.src e ∈ S then a e else 0)) := by
  unfold boundary
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib]

/-- Discrete integration by parts. This pairs voltages with currents,
or gauge parameters with the constraint at each site. -/
theorem work {K : Type*} [Ring K] (φ : V → K) (a : E → K) :
    ∑ x, φ x * G.boundary a x = ∑ e, G.grad φ e * a e := by
  simp only [boundary, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [grad, mul_sub, sub_mul, mul_ite, Finset.sum_sub_distrib]

def laplace (φ : V → ℝ) := G.boundary (G.grad φ)

theorem green (φ ψ : V → ℝ) :
    ∑ x, φ x * G.laplace ψ x = ∑ x, ψ x * G.laplace φ x := by
  unfold laplace
  rw [work, work]
  simp only [mul_comm]

theorem energy (φ : V → ℝ) : ∑ x, φ x * G.laplace φ x = ∑ e, (G.grad φ e)^2 := by
  rw [laplace, work]
  simp only [sq]

/-- Gradient and circulating currents are orthogonal. -/
theorem thomson_identity (a : E → ℝ) (φ : V → ℝ) (h : G.boundary a = G.laplace φ) :
    ∑ e, (a e)^2 = (∑ x, φ x * G.boundary a x) + ∑ e, (a e - G.grad φ e)^2 := by
  have cross : ∑ e, G.grad φ e * a e = ∑ e, (G.grad φ e)^2 := by
    rw [← G.work, h, energy]
  have split : ∑ e, (a e - G.grad φ e)^2 =
      ∑ e, ((a e)^2 - 2 * (G.grad φ e * a e) + (G.grad φ e)^2) :=
    Finset.sum_congr rfl fun e _ => by ring
  rw [split, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    G.work, cross]
  ring

/-- The electrostatic field is the unique minimizer at fixed charge. -/
theorem minimum (a : E → ℝ) (φ : V → ℝ) (h : G.boundary a = G.laplace φ) :
    (∑ e, (G.grad φ e)^2) ≤ ∑ e, (a e)^2 ∧
    ((∑ e, (G.grad φ e)^2) = ∑ e, (a e)^2 ↔ a = G.grad φ) := by
  rw [G.thomson_identity a φ h, h, energy]
  have nn (e : E) (_ : e ∈ Finset.univ) := sq_nonneg (a e - G.grad φ e)
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg nn), ?_⟩
  rw [eq_comm, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg nn]
  simp [funext_iff, sub_eq_zero]

open Matrix

def incidence : Matrix E V ℝ := Matrix.of fun e x =>
  (if x = G.dst e then 1 else 0) - (if x = G.src e then 1 else 0)

omit [Fintype E] in
theorem incidence_grad (φ : V → ℝ) : G.incidence *ᵥ φ = G.grad φ := by
  funext e
  simp [incidence, mulVec, dotProduct, grad, sub_mul, ite_mul, Finset.sum_sub_distrib]

omit [Fintype V] in
theorem incidence_boundary (a : E → ℝ) : G.incidenceᵀ *ᵥ a = G.boundary a := by
  funext x
  simp [incidence, mulVec, dotProduct, boundary, sub_mul, ite_mul]

/-- Every achievable charge admits a potential, with no connectedness
assumption. Potentials may differ by constants on individual components. -/
theorem poisson (a : E → ℝ) : ∃ φ, G.laplace φ = G.boundary a := by
  let B := G.incidence
  have eq : LinearMap.range (Bᵀ * B).mulVecLin = LinearMap.range Bᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rw [finrank_range_mulVecLin, finrank_range_mulVecLin, rank_transpose_mul_self, rank_transpose]
  have h : G.boundary a ∈ LinearMap.range (Bᵀ * B).mulVecLin := by
    rw [eq]
    exact ⟨a,G.incidence_boundary a⟩
  obtain ⟨φ,hφ⟩ := h
  refine ⟨φ,?_⟩
  rwa [mulVecLin_apply, ← mulVec_mulVec, show B = G.incidence from rfl,
    incidence_grad, incidence_boundary] at hφ

/-- A Hodge decomposition with the energy exactly split into two terms. -/
theorem hodge (a : E → ℝ) :
    ∃ (φ : V → ℝ) (b : E → ℝ), a = G.grad φ + b ∧ G.boundary b = 0 ∧
      (∑ e, (a e)^2) = (∑ e, (G.grad φ e)^2) + ∑ e, (b e)^2 := by
  obtain ⟨φ,h⟩ := G.poisson a
  refine ⟨φ,a - G.grad φ, (add_sub_cancel _ _).symm, ?_, ?_⟩
  · rw [boundary_sub, ← h]
    exact sub_self _
  · rw [G.thomson_identity a φ h.symm, ← h, G.energy]; rfl

end FluxGraph
end
end Theory
