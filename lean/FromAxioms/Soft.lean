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
  `fermion_soft_factor_outgoing` divides by the pole, and `fermion_soft_factor_scaling`
  shows that what is left over is of lower order in the soft momentum.
* `graviton_soft_factor_traceless` ties the trace in the spin 2 vertex to the polarization,
  and `graviton_polarization_exists` shows that a traceless polarization exists.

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
momentum. Vertex over propagator is `g ε(p,p)/(p·q)`: the momentum appears twice.

Kept for compatibility. Here `trε` is a free number with `trε = 0`, not tied to `ε`.
`graviton_soft_factor_traceless` takes the trace of `ε` itself. -/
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

/-- **The numerator for spin 1/2, with the soft momentum kept.** The top of the propagator
gives `2 (p·ε) u` plus a piece that carries one more power of the soft momentum. This theorem
is about the numerator only. `fermion_soft_factor_outgoing` divides by the pole `2 p·q`,
which turns the first piece into `(p·ε)/(p·q)`, the same as for a particle without spin, and
`fermion_soft_factor_scaling` shows that the second piece is of lower order. -/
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

/-! ## Spin 1/2: the whole factor, over the pole -/

section DiracPole

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The product of two spacetime vectors, written out. -/
theorem dot_eq (p q : Fin 4 → ℝ) :
    dot p q = -(p 0 * q 0) + p 1 * q 1 + p 2 * q 2 + p 3 * q 3 := by
  simp [dot, Fin.sum_univ_four, Forces.eta, Forces.sgn]

/-- Contracting with Dirac's matrices is additive. -/
theorem slash_add (γ : Fin 4 → R) (p q : Fin 4 → ℝ) :
    slash γ (p + q) = slash γ p + slash γ q := by
  simp [slash, add_smul, Finset.sum_add_distrib]

/-- Contracting with Dirac's matrices respects scaling. -/
theorem slash_smul (γ : Fin 4 → R) (t : ℝ) (p : Fin 4 → ℝ) :
    slash γ (t • p) = t • slash γ p := by
  simp [slash, Finset.smul_sum, smul_smul]

/-- **The soft factor of a particle of spin 1/2 that leaves.** Divide the numerator of
`fermion_soft_numerator` by the propagator's bottom `(p + q)² + m²`, which is `2 p·q` by
`pole_outgoing`. The result is the spinless factor `e (p·ε)/(p·q)` times the particle's
state `u`, plus a remainder `e (Q Γ u)/(2 p·q)`, where `Q` and `Γ` are `q` and `ε`
contracted with Dirac's matrices. `fermion_soft_factor_scaling` shows that the remainder is
of lower order in the soft momentum. -/
theorem fermion_soft_factor_outgoing {M : Type*} [AddCommGroup M] [Module R M]
    (γ : Fin 4 → R)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * Forces.eta μ ν) • (1 : R))
    (p q ε : Fin 4 → ℝ) (m e : ℝ) (hp : dot p p = -m ^ 2) (hq : dot q q = 0)
    (w : R) (hw : w * slash γ ε = slash γ ε * w) (u : M) (hu : slash γ p • u = w • u) :
    ((e / (dot (p + q) (p + q) + m ^ 2)) • (1 : R)) • ((slash γ (p + q) + w) • (slash γ ε • u))
      = ((e * (dot p ε / dot p q)) • (1 : R)) • u
        + ((e / (2 * dot p q)) • (1 : R)) • (slash γ q • (slash γ ε • u)) := by
  have hpole : dot (p + q) (p + q) + m ^ 2 = 2 * dot p q := by
    rw [dot_eq, dot_eq] at *
    simp only [Pi.add_apply]
    linear_combination hp + hq
  have hc : e / (2 * dot p q) * (2 * dot p ε) = e * (dot p ε / dot p q) := by
    rcases eq_or_ne (dot p q) 0 with h | h
    · simp [h]
    · field_simp
  rw [hpole, slash_add, fermion_soft_numerator γ hγ p q ε w hw u hu, smul_add, smul_smul,
    smul_mul_smul_comm, one_mul, hc]

/-- **The remainder is of lower order.** Scale the soft momentum, `q ↦ t q`. The factor
`e (p·ε)/(p·q)` grows like `1/t`, while the remainder of `fermion_soft_factor_outgoing` does
not change at all. So as the carrier gets soft, `t → 0`, the spinless factor dominates: a
particle of spin 1/2 gives the same leading soft factor as a particle of spin 0. -/
theorem fermion_soft_factor_scaling {M : Type*} [AddCommGroup M] [Module R M]
    (γ : Fin 4 → R)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * Forces.eta μ ν) • (1 : R))
    (p q ε : Fin 4 → ℝ) (m e : ℝ) (hp : dot p p = -m ^ 2) (hq : dot q q = 0)
    (w : R) (hw : w * slash γ ε = slash γ ε * w) (u : M) (hu : slash γ p • u = w • u)
    (t : ℝ) (ht : t ≠ 0) :
    ((e / (dot (p + t • q) (p + t • q) + m ^ 2)) • (1 : R))
        • ((slash γ (p + t • q) + w) • (slash γ ε • u))
      = ((t⁻¹ * (e * (dot p ε / dot p q))) • (1 : R)) • u
        + ((e / (2 * dot p q)) • (1 : R)) • (slash γ q • (slash γ ε • u)) := by
  have hq' : dot (t • q) (t • q) = 0 := by
    rw [dot_eq] at *
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination t ^ 2 * hq
  have hpq : dot p (t • q) = t * dot p q := by
    rw [dot_eq, dot_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [fermion_soft_factor_outgoing γ hγ p (t • q) ε m e hp hq' w hw u hu, hpq, slash_smul]
  congr 1
  · congr 2
    rw [mul_comm t, ← div_div]
    ring
  · rw [← smul_one_mul t (slash γ q), mul_smul, smul_smul, smul_mul_smul_comm, one_mul]
    congr 2
    rcases eq_or_ne (dot p q) 0 with h | h
    · simp [h]
    · field_simp

end DiracPole

/-! ## Spin 2: the trace of the polarization -/

/-- **The trace of a polarization with two slots**, taken with the metric:
`-ε(e₀, e₀) + ε(e₁, e₁) + ε(e₂, e₂) + ε(e₃, e₃)`. -/
noncomputable def metricTrace (ε : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) : ℝ :=
  ∑ μ, Forces.eta μ μ * ε (Pi.single μ 1) (Pi.single μ 1)

/-- **The soft factor of gravity, with the trace tied to the polarization.** The same as
`graviton_soft_factor_outgoing`, but the trace in the vertex is the metric trace of `ε`
itself, and the polarization is assumed to have zero trace. -/
theorem graviton_soft_factor_traceless (B : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hB : ∀ a b, B a b = B b a) (ε : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hεs : ∀ a b, ε a b = ε b a) (htr : metricTrace ε = 0) (p q : Fin 4 → ℝ) (m g : ℝ)
    (hp : B p p = -m ^ 2) (hq : B q q = 0) (hεq : ∀ v, ε q v = 0) :
    g * (ε p (p + q) + ε (p + q) p - metricTrace ε * (B p (p + q) + m ^ 2)) /
        (B (p + q) (p + q) + m ^ 2)
      = g * (ε p p / B p q) :=
  graviton_soft_factor_outgoing B hB ε hεs p q m g (metricTrace ε) hp hq hεq htr

/-- **A polarization of a graviton exists.** For the light ray `q = (1, 0, 0, 1)`, the form
`ε(a, b) = a₁ b₁ - a₂ b₂` is not zero, is symmetric, vanishes on `q`, and has zero trace. So
the assumptions on `ε` in `graviton_soft_factor_traceless` can all be met. -/
theorem graviton_polarization_exists :
    ∃ (ε : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) (q : Fin 4 → ℝ), ε ≠ 0 ∧ q ≠ 0 ∧ dot q q = 0 ∧
      (∀ a b, ε a b = ε b a) ∧ (∀ v, ε q v = 0) ∧ metricTrace ε = 0 := by
  refine ⟨Matrix.toBilin' (Matrix.diagonal ![0, 1, -1, 0]), ![1, 0, 0, 1], ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro h
    have h1 := congrArg (fun f => f (Pi.single 1 1) (Pi.single 1 1)) h
    simp [Matrix.toBilin'_apply'] at h1
  · intro h
    have h1 := congrFun h 0
    simp at h1
  · simp [dot_eq]
  · intro a b
    simp [Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal]
    ring
  · intro v
    simp [Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal]
  · simp [metricTrace, Matrix.toBilin'_apply', Fin.sum_univ_four, Forces.eta, Forces.sgn]

end FromAxioms.Soft
