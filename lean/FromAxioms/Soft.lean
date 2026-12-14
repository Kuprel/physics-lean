import Mathlib
import FromAxioms.Forces

/-!
# Step 9: where the soft factor comes from

`Forces.lean` takes the form of the soft factor as given. This file derives that form
from two simpler rules of quantum field theory, which stay cited:

* a carrier attaches to a line of the collision through one vertex, and
* between the vertex and the collision the particle travels with a propagator,
  which is one over `(momentum)² + m²`.

What is proved here.

* When the carrier is soft the propagator has a pole. The pole and the vertex combine
  to `e (p·ε)/(p·q)`. The sign flips for a particle that enters.
* Summed over the lines of a collision this is exactly `Forces.soft1`.
* A carrier of spin 2 gives `g ε(p,p)/(p·q)`.
* A particle of spin 1/2 gives the same leading factor as a particle of spin 0. Only the
  algebra of Dirac's matrices is used, and matrices with that algebra are written down.

The product of two spacetime vectors is a symmetric form `B`, and a particle of mass `m`
has `B p p = -m²`.
-/

namespace FromAxioms.Soft

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ## The pole -/

/-- **The pole, for a particle that leaves.** After the collision the particle has
momentum `p + q`, then gives off a carrier of momentum `q` and keeps `p`. If `p` is the
momentum of a real particle of mass `m` and the carrier has no mass, the bottom of the
propagator is `2 p·q`. It goes to zero as the carrier gets soft. -/
theorem pole_outgoing (B : LinearMap.BilinForm ℝ V) (hB : ∀ a b, B a b = B b a)
    (p q : V) (m : ℝ) (hp : B p p = -m ^ 2) (hq : B q q = 0) :
    B (p + q) (p + q) + m ^ 2 = 2 * B p q := by
  have h := hB q p
  simp only [map_add, LinearMap.add_apply]
  linarith

/-- **The pole, for a particle that enters.** The particle gives off the carrier first
and reaches the collision with momentum `p - q`. The bottom of the propagator has the
opposite sign. -/
theorem pole_incoming (B : LinearMap.BilinForm ℝ V) (hB : ∀ a b, B a b = B b a)
    (p q : V) (m : ℝ) (hp : B p p = -m ^ 2) (hq : B q q = 0) :
    B (p - q) (p - q) + m ^ 2 = -(2 * B p q) := by
  have h := hB q p
  simp only [map_sub, LinearMap.sub_apply]
  linarith

/-! ## Spin 1 carrier, particle without spin -/

/-- **The soft factor of a particle that leaves.** The vertex of a spinless particle is
its charge `e` times the sum of its momenta before and after, dotted with the
polarization `ε`. A carrier is polarized across its own momentum, `q·ε = 0`.
Vertex over propagator is `e (p·ε)/(p·q)`. -/
theorem scalar_soft_factor_outgoing (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ a b, B a b = B b a) (p q ε : V) (m e : ℝ)
    (hp : B p p = -m ^ 2) (hq : B q q = 0) (hε : B q ε = 0) :
    e * B (p + (p + q)) ε / (B (p + q) (p + q) + m ^ 2) = e * (B p ε / B p q) := by
  have hnum : B (p + (p + q)) ε = 2 * B p ε := by
    simp only [map_add, LinearMap.add_apply, hε]
    ring
  rw [pole_outgoing B hB p q m hp hq, hnum, mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- **The soft factor of a particle that enters.** The same with the opposite sign. -/
theorem scalar_soft_factor_incoming (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ a b, B a b = B b a) (p q ε : V) (m e : ℝ)
    (hp : B p p = -m ^ 2) (hq : B q q = 0) (hε : B q ε = 0) :
    e * B (p + (p - q)) ε / (B (p - q) (p - q) + m ^ 2) = -(e * (B p ε / B p q)) := by
  have hnum : B (p + (p - q)) ε = 2 * B p ε := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hε]
    ring
  rw [pole_incoming B hB p q m hp hq, hnum, div_neg, mul_div_assoc,
    mul_div_mul_left _ _ two_ne_zero]

/-- **The form of the soft factor is derived.** Add the pole terms of all the lines of a
collision. `s n` is `+1` for a particle that leaves and `-1` for one that enters. The sum
is exactly the factor `Forces.soft1` that Step 9 starts from. -/
theorem soft1_from_poles {ι : Type*} [Fintype ι] (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ a b, B a b = B b a) (s e m : ι → ℝ) (p : ι → V) (q ε : V)
    (hs : ∀ n, s n = 1 ∨ s n = -1) (hp : ∀ n, B (p n) (p n) = -m n ^ 2)
    (hq : B q q = 0) (hε : B q ε = 0) :
    ∑ n, e n * B (p n + (p n + s n • q)) ε /
        (B (p n + s n • q) (p n + s n • q) + m n ^ 2)
      = Forces.soft1 B s e p q ε := by
  unfold Forces.soft1
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases hs n with h | h
  · rw [h, one_smul, scalar_soft_factor_outgoing B hB (p n) q ε (m n) (e n) (hp n) hq hε]
    ring
  · rw [h, neg_one_smul, ← sub_eq_add_neg,
      scalar_soft_factor_incoming B hB (p n) q ε (m n) (e n) (hp n) hq hε]
    ring

/-! ## Spin 2 carrier -/

/-- **The soft factor of gravity.** A carrier of spin 2 has a polarization `ε` with two
slots. It is symmetric, it vanishes on the carrier's own momentum, and its trace `trε`
is zero. The vertex of a spinless particle with gravity is built from its energy and
momentum. Vertex over propagator is `g ε(p,p)/(p·q)`: the momentum appears twice. -/
theorem graviton_soft_factor_outgoing (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ a b, B a b = B b a) (ε : LinearMap.BilinForm ℝ V)
    (hεs : ∀ a b, ε a b = ε b a) (p q : V) (m g trε : ℝ)
    (hp : B p p = -m ^ 2) (hq : B q q = 0) (hεq : ∀ v, ε q v = 0) (htr : trε = 0) :
    g * (ε p (p + q) + ε (p + q) p - trε * (B p (p + q) + m ^ 2)) /
        (B (p + q) (p + q) + m ^ 2)
      = g * (ε p p / B p q) := by
  have h1 : ε p q = 0 := by rw [hεs p q]; exact hεq p
  have h2 : ε q p = 0 := hεq p
  have hnum : ε p (p + q) + ε (p + q) p - trε * (B p (p + q) + m ^ 2) = 2 * ε p p := by
    simp only [map_add, LinearMap.add_apply, h1, h2, htr]
    ring
  rw [pole_outgoing B hB p q m hp hq, hnum, mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]

/-! ## Particle of spin 1/2 -/

section Dirac

variable {R : Type*} [Ring R]

/-- **The numerator for spin 1/2.** `P` is the particle's momentum contracted with
Dirac's matrices and `Γ` is the polarization contracted the same way. They anticommute
to `z`, which stands for `2 p·ε`. The particle's state `u` obeys Dirac's equation
`P u = w u`. Then the top of the propagator, applied to the vertex, gives `z u`.
This is the `2 p·ε` of the spinless case. -/
theorem fermion_numerator {M : Type*} [AddCommGroup M] [Module R M]
    (P Γ z w : R) (u : M) (hanti : P * Γ + Γ * P = z) (hu : P • u = w • u)
    (hcomm : w * Γ = Γ * w) :
    (P + w) • (Γ • u) = z • u := by
  have h1 : (P * Γ) • u = z • u - (Γ * P) • u := by
    rw [← hanti, add_smul, add_sub_cancel_right]
  rw [add_smul, smul_smul, smul_smul, h1, hcomm, mul_smul, mul_smul, hu]
  abel

variable [Algebra ℝ R]

/-- A spacetime vector contracted with Dirac's matrices. -/
def slash (γ : Fin 4 → R) (p : Fin 4 → ℝ) : R := ∑ μ, p μ • γ μ

/-- The product of two spacetime vectors, written out with the metric of `Forces`. -/
def dot (p q : Fin 4 → ℝ) : ℝ := ∑ μ, ∑ ν, Forces.eta μ ν * p μ * q ν

/-- Dirac's matrices anticommute to the metric. Then two contracted vectors
anticommute to twice their product. -/
theorem slash_anticomm (γ : Fin 4 → R)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * Forces.eta μ ν) • (1 : R))
    (p q : Fin 4 → ℝ) :
    slash γ p * slash γ q + slash γ q * slash γ p = (2 * dot p q) • (1 : R) := by
  have key : ∀ μ ν, (p μ • γ μ) * (q ν • γ ν) + (q ν • γ ν) * (p μ • γ μ)
      = (2 * (Forces.eta μ ν * p μ * q ν)) • (1 : R) := by
    intro μ ν
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (q ν) (p μ), ← smul_add, hγ,
      smul_smul]
    congr 1
    ring
  calc slash γ p * slash γ q + slash γ q * slash γ p
      = ∑ μ, ∑ ν, ((p μ • γ μ) * (q ν • γ ν) + (q ν • γ ν) * (p μ • γ μ)) := by
        simp only [slash, Finset.sum_mul_sum, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
    _ = (2 * dot p q) • (1 : R) := by
        simp only [key, dot, Finset.mul_sum, Finset.sum_smul]

/-- **Spin does not change the soft factor.** With the soft momentum `Q` kept, the top
of the propagator gives `2 (p·ε) u` plus a piece that carries one more power of the soft
momentum. Over the pole `2 p·q` the first piece is `(p·ε)/(p·q)`, the same as for a
particle without spin, and the second piece stays finite. -/
theorem fermion_soft_numerator {M : Type*} [AddCommGroup M] [Module R M]
    (γ : Fin 4 → R)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * Forces.eta μ ν) • (1 : R))
    (p q ε : Fin 4 → ℝ) (w : R) (hw : w * slash γ ε = slash γ ε * w) (u : M)
    (hu : slash γ p • u = w • u) :
    (slash γ p + slash γ q + w) • (slash γ ε • u)
      = ((2 * dot p ε) • (1 : R)) • u + slash γ q • (slash γ ε • u) := by
  have h := fermion_numerator (slash γ p) (slash γ ε) _ w u (slash_anticomm γ hγ p ε) hu hw
  have h' : (slash γ p + slash γ q + w) • (slash γ ε • u)
      = (slash γ p + w) • (slash γ ε • u) + slash γ q • (slash γ ε • u) := by
    rw [← add_smul]
    congr 1
    abel
  rw [h', h]

end Dirac

/-! ## Dirac's matrices exist -/

/-- Dirac's matrix for time. -/
def g0 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- Dirac's matrix for the first direction of space. -/
def g1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

/-- Dirac's matrix for the second direction of space. -/
def g2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, -Complex.I, 0, 0; Complex.I, 0, 0, 0]

/-- Dirac's matrix for the third direction of space. -/
def g3 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]

/-- The four matrices as one family. -/
def gam : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := ![g0, g1, g2, g3]

theorem g00 : g0 * g0 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g0]

theorem g11 : g1 * g1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g1]

theorem g22 : g2 * g2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g2]

theorem g33 : g3 * g3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g3]

theorem g01 : g0 * g1 + g1 * g0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g0, g1]

theorem g02 : g0 * g2 + g2 * g0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g0, g2]

theorem g03 : g0 * g3 + g3 * g0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g0, g3]

theorem g12 : g1 * g2 + g2 * g1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g1, g2]

theorem g13 : g1 * g3 + g3 * g1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g1, g3]

theorem g23 : g2 * g3 + g3 * g2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g2, g3]

/-- **The assumption is not empty.** These four matrices anticommute to the metric, so
the theorems about spin 1/2 above apply to them. -/
theorem gam_clifford (μ ν : Fin 4) :
    gam μ * gam ν + gam ν * gam μ
      = (2 * Forces.eta μ ν) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hd : ∀ c : ℝ, (2 * c) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = c • 1 + c • 1 := by
    intro c
    rw [mul_comm, mul_smul, two_smul, smul_add]
  have h10 := (add_comm (g1 * g0) (g0 * g1)).trans g01
  have h20 := (add_comm (g2 * g0) (g0 * g2)).trans g02
  have h30 := (add_comm (g3 * g0) (g0 * g3)).trans g03
  have h21 := (add_comm (g2 * g1) (g1 * g2)).trans g12
  have h31 := (add_comm (g3 * g1) (g1 * g3)).trans g13
  have h32 := (add_comm (g3 * g2) (g2 * g3)).trans g23
  rw [hd]
  fin_cases μ <;> fin_cases ν <;>
    simp [gam, g00, g11, g22, g33, g01, g02, g03, g12, g13, g23, h10, h20, h30, h21, h31, h32,
      Forces.eta, Forces.sgn]

end FromAxioms.Soft
