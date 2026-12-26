import Mathlib
import math.Forces

/-!
# Curvature, the Bianchi identities, and why Einstein's tensor is conserved

Lean's library does not yet have the curvature of a curved space. This file builds what the
page needs from the ground up, in coordinates.

## The setting

Everything happens in one coordinate patch. The functions on the patch form a commutative
algebra `A` over the real numbers. It comes with `n` partial derivatives `δ 0`, `δ 1`, and so
on. Each obeys the product rule, and they commute with each other (`Commuting`). Nothing else
about `A` is used. Smooth functions on `ℝⁿ` are such an algebra (`smoothD_commuting`), and so
are polynomials (`polynomial_derivatives_commute`).

A connection is a family of matrices `Γ c`. The entry `(Γ c) a b` is the symbol usually
written with upper index `a` and lower indices `c`, `b`. The curvature `curvature δ Γ c d` is
a matrix for each pair of directions. Its entry `a b` is the Riemann tensor with upper index
`a` and lower indices `b`, `c`, `d`. Writing the curvature as a matrix keeps most proofs free
of index sums.

A metric is a symmetric matrix `g` with a matrix `ginv` such that `g * ginv = 1`. No sign
condition is put on the metric, so the results hold for space and for spacetime alike.

## What is proved

* `gauge_bianchi`: the Bianchi identity of any connection. `second_bianchi` and
  `first_bianchi`: the second and the first Bianchi identity of a torsion-free connection.
* `lowered_curvature_antisymm`: for a connection compatible with a metric, the Riemann tensor
  with all indices down changes sign when its first two indices are swapped.
  `lowered_curvature_pair_symm`: it does not change when the first pair of indices is swapped
  with the second pair.
* `exists_unique_connection`: a metric has exactly one torsion-free compatible connection.
  Christoffel's formula `leviCivita` gives it.
* `ricci_symm`: the Ricci tensor is symmetric.
* `contracted_bianchi`: the divergence of the Ricci tensor is half the derivative of the
  scalar curvature.
* `einstein_tensor_conserved`: Einstein's tensor has zero divergence. `conserved_iff` says
  that a number times the Ricci tensor plus a function times the metric has zero divergence
  exactly when it is a multiple of Einstein's tensor plus a constant times the metric.
* `cosmological_constant_step` and `einstein_equation_with_cosmological_constant`: the last
  step of Jacobson's argument. If the Ricci tensor plus an unknown function times the metric
  equals a constant times a conserved source, then Einstein's equation holds with a
  cosmological constant.
* `lowered_curvature_formula`, `riemann_to_first_order`, `weak_field_riemann`: the Riemann
  tensor in terms of the metric, and its weak-field limit.
* `small_field_riemann`, `smooth_small_field_riemann`: for the flat metric plus `ε h`, with
  `ε² = 0` and `h` any symmetric matrix of functions, the Riemann tensor is exactly `ε` times
  the first-order expression in `h`. For smooth functions on `ℝ⁴` this is any smooth small
  field, not one wave.
* `WeakWave.einstein_first_order`: for the flat metric plus one small wave, Einstein's tensor
  agrees to first order with the first-order tensor that the file on forces starts from.
  `firstOrder_einstein` is the same statement in a model where first order is exact.
* `weak_field_conservation_from_bianchi`: the first-order tensor of the file on forces has
  zero divergence. Here this follows from `einstein_tensor_conserved`.
* `curved_example_meets_assumptions`: a metric with polynomial entries and scalar curvature
  `-2` meets every assumption, so the theorems are not empty.
* `smooth_einstein_tensor_conserved` and `smooth_einstein_equation`: the conservation law and
  the last step of Jacobson's argument for smooth fields on `ℝⁿ`. There the cosmological
  constant is a real number.

## Scope

This file treats one coordinate patch. `CoordinateChange`, `RiemannChange`, `EinsteinChange`
and `SmoothCoordinates` prove the transformation laws and conservation on overlaps. A global
atlas is outside their scope. The first-order theorems for the Ricci and Einstein tensors
treat a single plane wave on a flat background, as in the file on forces. For the Riemann
tensor, `smooth_small_field_riemann` treats any smooth small field.
-/

open Matrix

namespace Theory.Curvature

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

/-! ## Derivatives of functions and of matrices of functions -/

/-- The partial derivatives commute. Differentiating along `i` and then along `j` gives the
same result as along `j` and then along `i`. -/
def Commuting (δ : Fin n → Derivation ℝ A A) : Prop :=
  ∀ i j f, δ i (δ j f) = δ j (δ i f)

/-- Apply a derivative to every entry of a matrix. -/
def dMat (D : Derivation ℝ A A) (M : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  M.map D

@[simp] theorem dMat_apply (D : Derivation ℝ A A) (M : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    dMat D M i j = D (M i j) := rfl

theorem dMat_add (D : Derivation ℝ A A) (M N : Matrix (Fin n) (Fin n) A) :
    dMat D (M + N) = dMat D M + dMat D N := by
  ext i j; simp

theorem dMat_sub (D : Derivation ℝ A A) (M N : Matrix (Fin n) (Fin n) A) :
    dMat D (M - N) = dMat D M - dMat D N := by
  ext i j; simp

theorem dMat_neg (D : Derivation ℝ A A) (M : Matrix (Fin n) (Fin n) A) :
    dMat D (-M) = -dMat D M := by
  ext i j; simp

theorem dMat_zero (D : Derivation ℝ A A) :
    dMat D (0 : Matrix (Fin n) (Fin n) A) = 0 := by
  ext i j; simp

theorem dMat_one (D : Derivation ℝ A A) :
    dMat D (1 : Matrix (Fin n) (Fin n) A) = 0 := by
  ext i j
  rw [dMat_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem dMat_transpose (D : Derivation ℝ A A) (M : Matrix (Fin n) (Fin n) A) :
    dMat D Mᵀ = (dMat D M)ᵀ := rfl

theorem dMat_sum {ι : Type*} (D : Derivation ℝ A A) (s : Finset ι)
    (M : ι → Matrix (Fin n) (Fin n) A) :
    dMat D (∑ i ∈ s, M i) = ∑ i ∈ s, dMat D (M i) := by
  ext a b; simp [Matrix.sum_apply]

/-- The product rule for a scalar times a matrix. -/
theorem dMat_smul (D : Derivation ℝ A A) (a : A) (M : Matrix (Fin n) (Fin n) A) :
    dMat D (a • M) = D a • M + a • dMat D M := by
  ext i j
  simp only [dMat_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Derivation.leibniz]
  ring

/-- The product rule for matrices. The derivative of a product is the derivative of the first
factor times the second, plus the first times the derivative of the second. -/
theorem dMat_mul (D : Derivation ℝ A A) (M N : Matrix (Fin n) (Fin n) A) :
    dMat D (M * N) = dMat D M * N + M * dMat D N := by
  ext i j
  simp only [dMat_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Commuting derivatives also commute on matrices. -/
theorem dMat_comm {δ : Fin n → Derivation ℝ A A} (hδ : Commuting δ) (i j : Fin n)
    (M : Matrix (Fin n) (Fin n) A) :
    dMat (δ i) (dMat (δ j) M) = dMat (δ j) (dMat (δ i) M) := by
  ext a b; exact hδ i j (M a b)

/-- The derivative of a trace is the trace of the derivative. -/
theorem map_trace (D : Derivation ℝ A A) (M : Matrix (Fin n) (Fin n) A) :
    D (Matrix.trace M) = Matrix.trace (dMat D M) := by
  simp [Matrix.trace, map_sum]

/-- In an algebra over the real numbers, an element equal to its own negative is zero. -/
theorem eq_zero_of_eq_neg {x : A} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel x
  calc x = (1 / 2 : ℝ) • ((2 : ℝ) • x) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h2, smul_zero]

/-! ## Connections and curvature -/

variable (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Matrix (Fin n) (Fin n) A)

/-- A connection is torsion free when its symbols are symmetric in the two lower indices.
Here `(Γ c) a b` stands for the symbol with upper index `a` and lower indices `c`, `b`. -/
def TorsionFree : Prop :=
  ∀ c a b, (Γ c) a b = (Γ b) a c

/-- The curvature of a connection. For each pair of directions `c`, `d` it is a matrix, and
its entry `a`, `b` is the Riemann tensor with upper index `a` and lower indices `b`, `c`, `d`. -/
def curvature (c d : Fin n) : Matrix (Fin n) (Fin n) A :=
  dMat (δ c) (Γ d) - dMat (δ d) (Γ c) + Γ c * Γ d - Γ d * Γ c

/-- The curvature changes sign when its two directions are swapped. -/
theorem curvature_antisymm (c d : Fin n) : curvature δ Γ c d = -curvature δ Γ d c := by
  simp only [curvature]; abel

/-- The curvature in a repeated direction is zero. -/
theorem curvature_self (c : Fin n) : curvature δ Γ c c = 0 := by
  simp only [curvature]; abel

/-- The covariant derivative of a matrix of functions that carries one upper and one lower
index. -/
def gaugeD (e : Fin n) (X : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  dMat (δ e) X + Γ e * X - X * Γ e

/-- **Bianchi identity, first form.** The covariant derivatives of the curvature, summed over
the three cyclic orders of the directions, cancel. This holds for every connection. It uses
only the product rule and the fact that partial derivatives commute. -/
theorem gauge_bianchi (hδ : Commuting δ) (c d e : Fin n) :
    gaugeD δ Γ e (curvature δ Γ c d) + gaugeD δ Γ c (curvature δ Γ d e)
      + gaugeD δ Γ d (curvature δ Γ e c) = 0 := by
  simp only [gaugeD, curvature, dMat_add, dMat_sub, dMat_mul]
  rw [dMat_comm hδ c e (Γ d), dMat_comm hδ d e (Γ c), dMat_comm hδ d c (Γ e)]
  noncomm_ring

/-- The full covariant derivative of a quantity like the curvature: a matrix for each pair of
directions. Besides the two matrix indices it also corrects the two direction indices. -/
def nablaForm (e : Fin n) (X : Fin n → Fin n → Matrix (Fin n) (Fin n) A) (c d : Fin n) :
    Matrix (Fin n) (Fin n) A :=
  gaugeD δ Γ e (X c d) - ∑ f, (Γ e) f c • X f d - ∑ f, (Γ e) f d • X c f

/-- The correction terms of two neighboring covariant derivatives cancel in pairs when the
connection is torsion free. -/
theorem extra_cancel (htf : TorsionFree Γ) (x y z : Fin n) :
    ∑ f, (Γ x) f y • curvature δ Γ f z + ∑ f, (Γ y) f x • curvature δ Γ z f = 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [htf y f x, curvature_antisymm δ Γ z f, smul_neg, add_neg_cancel]

/-- **The second Bianchi identity.** For a torsion-free connection, the full covariant
derivatives of the Riemann tensor, summed over the three cyclic orders, cancel. -/
theorem second_bianchi (hδ : Commuting δ) (htf : TorsionFree Γ) (c d e : Fin n) :
    nablaForm δ Γ e (curvature δ Γ) c d + nablaForm δ Γ c (curvature δ Γ) d e
      + nablaForm δ Γ d (curvature δ Γ) e c = 0 := by
  have key : ∀ (Ge Gc Gd a1 a2 b1 b2 c1 c2 : Matrix (Fin n) (Fin n) A),
      Ge + Gc + Gd = 0 → a1 + b2 = 0 → c1 + a2 = 0 → b1 + c2 = 0 →
      (Ge - a1 - a2) + (Gc - b1 - b2) + (Gd - c1 - c2) = 0 := by
    intro Ge Gc Gd a1 a2 b1 b2 c1 c2 h1 h2 h3 h4
    have : (Ge - a1 - a2) + (Gc - b1 - b2) + (Gd - c1 - c2)
        = (Ge + Gc + Gd) - (a1 + b2) - (c1 + a2) - (b1 + c2) := by abel
    rw [this, h1, h2, h3, h4]; simp
  exact key _ _ _ _ _ _ _ _ _ (gauge_bianchi δ Γ hδ c d e) (extra_cancel δ Γ htf e c d)
    (extra_cancel δ Γ htf d e c) (extra_cancel δ Γ htf c d e)

/-- **The first Bianchi identity.** For a torsion-free connection, the Riemann tensor summed
over the three cyclic orders of its lower indices is zero. -/
theorem first_bianchi (htf : TorsionFree Γ) (a b c d : Fin n) :
    (curvature δ Γ c d) a b + (curvature δ Γ d b) a c + (curvature δ Γ b c) a d = 0 := by
  have h1 : (Γ d) a b = (Γ b) a d := htf d a b
  have h2 : (Γ c) a b = (Γ b) a c := htf c a b
  have h3 : (Γ d) a c = (Γ c) a d := htf d a c
  have h4 : ∀ e, (Γ d) e b = (Γ b) e d := fun e => htf d e b
  have h5 : ∀ e, (Γ c) e b = (Γ b) e c := fun e => htf c e b
  have h6 : ∀ e, (Γ d) e c = (Γ c) e d := fun e => htf d e c
  simp only [curvature, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, dMat_apply,
    h1, h2, h3, h4, h5, h6]
  ring

/-! ## A metric -/

variable (g ginv : Matrix (Fin n) (Fin n) A)

/-- The connection is compatible with the metric `g`: the covariant derivative of `g` is
zero. Written out, the derivative of `g` equals the two correction terms. -/
def Compatible : Prop :=
  ∀ c, dMat (δ c) g = (Γ c)ᵀ * g + g * Γ c

/-- **The lowered Riemann tensor is antisymmetric in its first two indices.** If the
connection is compatible with a symmetric metric `g`, then `g` times the curvature is an
antisymmetric matrix. -/
theorem lowered_curvature_antisymm (hδ : Commuting δ) (hg : gᵀ = g)
    (hc : Compatible δ Γ g) (c d : Fin n) :
    (g * curvature δ Γ c d)ᵀ = -(g * curvature δ Γ c d) := by
  have key : (curvature δ Γ c d)ᵀ * g + g * curvature δ Γ c d = 0 := by
    have h1 : dMat (δ c) (dMat (δ d) g) = dMat (δ c) ((Γ d)ᵀ * g + g * Γ d) := by rw [hc d]
    have h2 : dMat (δ d) (dMat (δ c) g) = dMat (δ d) ((Γ c)ᵀ * g + g * Γ c) := by rw [hc c]
    rw [dMat_add, dMat_mul, dMat_mul, dMat_transpose, hc c] at h1
    rw [dMat_add, dMat_mul, dMat_mul, dMat_transpose, hc d] at h2
    have h3 := dMat_comm hδ c d g
    rw [h1, h2] at h3
    rw [← sub_eq_zero] at h3
    rw [← h3]
    simp only [curvature, transpose_add, transpose_sub, transpose_mul]
    noncomm_ring
  rw [transpose_mul, hg]
  exact eq_neg_of_add_eq_zero_left key

/-- The first Bianchi identity with the upper index lowered. -/
theorem lowered_first_bianchi (htf : TorsionFree Γ) (a b c d : Fin n) :
    (g * curvature δ Γ c d) a b + (g * curvature δ Γ d b) a c
      + (g * curvature δ Γ b c) a d = 0 := by
  simp only [Matrix.mul_apply, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [first_bianchi δ Γ htf e b c d, mul_zero]

/-- **The pair symmetry of the Riemann tensor.** With all indices down, swapping the first
pair of indices with the second pair changes nothing. This follows from the first Bianchi
identity and the two sign changes above. -/
theorem lowered_curvature_pair_symm (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hc : Compatible δ Γ g) (a b c d : Fin n) :
    (g * curvature δ Γ c d) a b = (g * curvature δ Γ a b) c d := by
  have hi : ∀ a b c d, (g * curvature δ Γ c d) a b = -(g * curvature δ Γ d c) a b := by
    intro a b c d
    rw [curvature_antisymm δ Γ c d, mul_neg, Matrix.neg_apply]
  have hii : ∀ a b c d, (g * curvature δ Γ c d) b a = -(g * curvature δ Γ c d) a b := by
    intro a b c d
    have h := congrFun (congrFun (lowered_curvature_antisymm δ Γ g hδ hg hc c d) a) b
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
  have hB := lowered_first_bianchi δ Γ g htf
  have key : ((g * curvature δ Γ c d) a b - (g * curvature δ Γ a b) c d)
      + ((g * curvature δ Γ c d) a b - (g * curvature δ Γ a b) c d) = 0 := by
    linear_combination hB a b c d - hB b c d a - hB c d a b + hB d a b c + hii a b c d
      - hii c d a b + hii a c b d - hi a c b d - hii a d b c + hii b c d a - hii b d c a
      + hi b d c a
  have h2 : (g * curvature δ Γ c d) a b - (g * curvature δ Γ a b) c d
      = -((g * curvature δ Γ c d) a b - (g * curvature δ Γ a b) c d) :=
    eq_neg_of_add_eq_zero_left key
  exact sub_eq_zero.mp (eq_zero_of_eq_neg h2)

omit [Algebra ℝ A] in
/-- The inverse of a symmetric matrix is symmetric. -/
theorem inverse_symm (hg : gᵀ = g) (hinv : g * ginv = 1) : ginvᵀ = ginv := by
  calc ginvᵀ = ginvᵀ * (g * ginv) := by rw [hinv, mul_one]
    _ = (ginvᵀ * gᵀ) * ginv := by rw [hg, mul_assoc]
    _ = (g * ginv)ᵀ * ginv := by rw [transpose_mul]
    _ = ginv := by rw [hinv, transpose_one, one_mul]

omit [Algebra ℝ A] in
/-- A right inverse of a square matrix is also a left inverse. -/
theorem inverse_left (hinv : g * ginv = 1) : ginv * g = 1 :=
  mul_eq_one_comm.mp hinv

/-! ## The Levi-Civita connection -/

/-- The Levi-Civita connection of a metric, given by Christoffel's formula. -/
noncomputable def leviCivita (c : Fin n) : Matrix (Fin n) (Fin n) A :=
  fun a b => (1 / 2 : ℝ) • ∑ e, ginv a e * (δ c (g e b) + δ b (g e c) - δ e (g c b))

/-- The Levi-Civita connection is torsion free. -/
theorem leviCivita_torsion_free (hg : gᵀ = g) : TorsionFree (leviCivita δ g ginv) := by
  intro c a b
  have hs : g c b = g b c := by
    have := congrFun (congrFun hg b) c
    rwa [Matrix.transpose_apply] at this
  simp only [leviCivita]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hs, add_comm (δ c (g e b))]

/-- Lowering the upper index of the Levi-Civita symbols with the metric undoes the inverse
metric in Christoffel's formula. -/
theorem leviCivita_lower (hinv : g * ginv = 1) (c a b : Fin n) :
    ∑ e, g b e * leviCivita δ g ginv c e a
      = (1 / 2 : ℝ) • (δ c (g b a) + δ a (g b c) - δ b (g c a)) := by
  simp only [leviCivita, mul_smul_comm, ← Finset.smul_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ f, ∑ e, g b e * (ginv e f * (δ c (g f a) + δ a (g f c) - δ f (g c a)))
      = (g * ginv) b f * (δ c (g f a) + δ a (g f c) - δ f (g c a)) := by
    intro f
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [h, hinv, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The Levi-Civita connection is compatible with the metric. -/
theorem leviCivita_compatible (hg : gᵀ = g) (hinv : g * ginv = 1) :
    Compatible δ (leviCivita δ g ginv) g := by
  intro c
  have hs : ∀ i j, g i j = g j i := by
    intro i j
    have := congrFun (congrFun hg j) i
    rwa [Matrix.transpose_apply] at this
  ext a b
  simp only [dMat_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have e1 : ∑ e, leviCivita δ g ginv c e a * g e b
      = (1 / 2 : ℝ) • (δ c (g b a) + δ a (g b c) - δ b (g c a)) := by
    rw [← leviCivita_lower δ g ginv hinv c a b]
    exact Finset.sum_congr rfl fun e _ => by rw [hs e b, mul_comm]
  rw [e1, leviCivita_lower δ g ginv hinv c b a, hs b a, hs b c, hs c a, ← smul_add]
  have : δ c (g a b) + δ a (g c b) - δ b (g a c) + (δ c (g a b) + δ b (g a c) - δ a (g c b))
      = (2 : ℝ) • δ c (g a b) := by
    rw [two_smul]; abel
  rw [this, smul_smul]
  norm_num

/-- **Christoffel's formula with the index lowered.** For a torsion-free connection that is
compatible with a symmetric metric, the symbols with their upper index lowered are fixed by
the first derivatives of the metric. -/
theorem lowered_symbols (hg : gᵀ = g) (htf : TorsionFree Γ) (hc : Compatible δ Γ g)
    (c a b : Fin n) :
    (g * Γ c) a b = (1 / 2 : ℝ) • (δ c (g a b) + δ b (g a c) - δ a (g c b)) := by
  have hs : ∀ i j, g i j = g j i := by
    intro i j
    have := congrFun (congrFun hg j) i
    rwa [Matrix.transpose_apply] at this
  have hL : ∀ c a b, δ c (g a b) = (g * Γ c) b a + (g * Γ c) a b := by
    intro c a b
    have h := congrFun (congrFun (hc c) a) b
    simp only [dMat_apply, Matrix.add_apply] at h
    rw [h]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun e _ => by rw [hs e b, mul_comm]
  have hT : ∀ c a b, (g * Γ c) a b = (g * Γ b) a c := by
    intro c a b
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun e _ => by rw [htf c e b]
  have hk : δ c (g a b) + δ b (g a c) - δ a (g c b) = (2 : ℝ) • (g * Γ c) a b := by
    rw [hL c a b, hL b a c, hL a c b, hT a b c, hT a c b, hT b a c, two_smul]
    abel
  rw [hk, smul_smul]
  norm_num

/-- **The Levi-Civita connection is the only one.** A connection that is torsion free and
compatible with the metric is given by Christoffel's formula. -/
theorem leviCivita_unique (hg : gᵀ = g) (hinv : g * ginv = 1) (htf : TorsionFree Γ)
    (hc : Compatible δ Γ g) (c : Fin n) : Γ c = leviCivita δ g ginv c := by
  have hinv' := inverse_left g ginv hinv
  have hk : ∀ b e, δ c (g e b) + δ b (g e c) - δ e (g c b) = (2 : ℝ) • (g * Γ c) e b := by
    intro b e
    rw [lowered_symbols δ Γ g hg htf hc c e b, smul_smul]
    norm_num
  ext a b
  simp only [leviCivita, hk, mul_smul_comm, ← Finset.smul_sum, smul_smul]
  norm_num
  rw [← Matrix.mul_apply, ← mul_assoc, hinv', one_mul]

/-- **The fundamental theorem of Riemannian geometry, in coordinates.** A symmetric metric
with an inverse has exactly one connection that is torsion free and compatible with it. -/
theorem exists_unique_connection (hg : gᵀ = g) (hinv : g * ginv = 1) :
    ∃! Γ : Fin n → Matrix (Fin n) (Fin n) A, TorsionFree Γ ∧ Compatible δ Γ g := by
  refine ⟨leviCivita δ g ginv,
    ⟨leviCivita_torsion_free δ g ginv hg, leviCivita_compatible δ g ginv hg hinv⟩, ?_⟩
  rintro Γ' ⟨htf, hc⟩
  funext c
  exact leviCivita_unique δ Γ' g ginv hg hinv htf hc c

/-! ## The Ricci tensor and the scalar curvature -/

/-- The Ricci tensor: the Riemann tensor with its upper index summed against its second
lower index. -/
def ricci : Matrix (Fin n) (Fin n) A :=
  fun b d => ∑ a, curvature δ Γ a d a b

/-- The scalar curvature: the Ricci tensor summed against the inverse metric. -/
def scalar : A :=
  ∑ b, ∑ d, ginv b d * ricci δ Γ b d

/-- The curvature matrix of a metric connection has zero trace. -/
theorem curvature_trace_zero (hδ : Commuting δ) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (hc : Compatible δ Γ g) (c d : Fin n) : Matrix.trace (curvature δ Γ c d) = 0 := by
  have hinv' := inverse_left g ginv hinv
  have hs := inverse_symm g ginv hg hinv
  have hN := lowered_curvature_antisymm δ Γ g hδ hg hc c d
  have hF : ginv * (g * curvature δ Γ c d) = curvature δ Γ c d := by
    rw [← mul_assoc, hinv', one_mul]
  apply eq_zero_of_eq_neg
  calc Matrix.trace (curvature δ Γ c d)
      = Matrix.trace (ginv * (g * curvature δ Γ c d)) := by rw [hF]
    _ = Matrix.trace ((ginv * (g * curvature δ Γ c d))ᵀ) := (Matrix.trace_transpose _).symm
    _ = Matrix.trace (-(g * curvature δ Γ c d) * ginv) := by rw [transpose_mul, hN, hs]
    _ = -Matrix.trace ((g * curvature δ Γ c d) * ginv) := by rw [neg_mul, Matrix.trace_neg]
    _ = -Matrix.trace (ginv * (g * curvature δ Γ c d)) := by rw [Matrix.trace_mul_comm]
    _ = -Matrix.trace (curvature δ Γ c d) := by rw [hF]

/-- **The Ricci tensor is symmetric.** This holds for the connection of a metric: torsion
free and compatible with a symmetric metric that has an inverse. -/
theorem ricci_symm (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (b d : Fin n) :
    ricci δ Γ b d = ricci δ Γ d b := by
  have h : ∑ a, ((curvature δ Γ a d) a b + (curvature δ Γ d b) a a
      + (curvature δ Γ b a) a d) = 0 :=
    Finset.sum_eq_zero fun a _ => first_bianchi δ Γ htf a b a d
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  have ht : ∑ a, (curvature δ Γ d b) a a = 0 := by
    simpa [Matrix.trace] using curvature_trace_zero δ Γ g ginv hδ hg hinv hc d b
  have h3 : ∑ a, (curvature δ Γ b a) a d = -ricci δ Γ d b := by
    simp only [ricci]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [curvature_antisymm δ Γ b a, Matrix.neg_apply]
  rw [ht, h3, add_zero] at h
  have h' : ricci δ Γ b d + -ricci δ Γ d b = 0 := h
  linear_combination h'

/-! ## Covariant derivatives of two-index quantities -/

/-- The covariant derivative of a quantity with two lower indices, such as the metric or the
Ricci tensor. -/
def nablaLow (e : Fin n) (S : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  dMat (δ e) S - (Γ e)ᵀ * S - S * Γ e

/-- The divergence of a quantity with two lower indices. Take its covariant derivative and
sum the derivative index against the first index with the inverse metric. -/
def divergence (S : Matrix (Fin n) (Fin n) A) (d : Fin n) : A :=
  ∑ b, ∑ e, ginv b e * nablaLow δ Γ e S b d

/-- The covariant derivative of the metric is zero. This restates compatibility. -/
theorem nablaLow_metric (hc : Compatible δ Γ g) (e : Fin n) : nablaLow δ Γ e g = 0 := by
  simp only [nablaLow, hc e]; abel

theorem nablaLow_add (e : Fin n) (S T : Matrix (Fin n) (Fin n) A) :
    nablaLow δ Γ e (S + T) = nablaLow δ Γ e S + nablaLow δ Γ e T := by
  simp only [nablaLow, dMat_add, mul_add, add_mul]; abel

theorem nablaLow_sub (e : Fin n) (S T : Matrix (Fin n) (Fin n) A) :
    nablaLow δ Γ e (S - T) = nablaLow δ Γ e S - nablaLow δ Γ e T := by
  simp only [nablaLow, dMat_sub, mul_sub, sub_mul]; abel

/-- The product rule for the covariant derivative of a function times a tensor. -/
theorem nablaLow_smul (e : Fin n) (a : A) (S : Matrix (Fin n) (Fin n) A) :
    nablaLow δ Γ e (a • S) = δ e a • S + a • nablaLow δ Γ e S := by
  simp only [nablaLow, dMat_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]; abel

/-- The covariant derivative of an antisymmetric quantity is antisymmetric. -/
theorem nablaLow_antisymm (x : Fin n) (N : Matrix (Fin n) (Fin n) A) (hN : Nᵀ = -N) :
    (nablaLow δ Γ x N)ᵀ = -nablaLow δ Γ x N := by
  simp only [nablaLow, transpose_sub, transpose_mul, transpose_transpose, ← dMat_transpose, hN,
    dMat_neg, mul_neg, neg_mul]
  abel

/-- Lowering an index with the metric commutes with the covariant derivative. -/
theorem lower_gaugeD (hc : Compatible δ Γ g) (x : Fin n) (Y : Matrix (Fin n) (Fin n) A) :
    g * gaugeD δ Γ x Y = nablaLow δ Γ x (g * Y) := by
  simp only [gaugeD, nablaLow, dMat_mul, hc x]
  noncomm_ring

/-- The derivative of the inverse metric, read off from compatibility. It says that the
covariant derivative of the inverse metric is zero. -/
theorem dMat_inverse (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (c : Fin n) :
    dMat (δ c) ginv = -(Γ c * ginv) - ginv * (Γ c)ᵀ := by
  have hinv' := inverse_left g ginv hinv
  have h0 : dMat (δ c) (g * ginv) = 0 := by rw [hinv, dMat_one]
  rw [dMat_mul, hc c] at h0
  have h1 : g * dMat (δ c) ginv = -((Γ c)ᵀ + g * Γ c * ginv) := by
    have h : ((Γ c)ᵀ * g + g * Γ c) * ginv = (Γ c)ᵀ + g * Γ c * ginv := by
      rw [add_mul, mul_assoc, hinv, mul_one]
    rw [h] at h0
    exact eq_neg_of_add_eq_zero_right h0
  calc dMat (δ c) ginv = ginv * (g * dMat (δ c) ginv) := by rw [← mul_assoc, hinv', one_mul]
    _ = -(Γ c * ginv) - ginv * (Γ c)ᵀ := by
      rw [h1, mul_neg, mul_add, ← mul_assoc, ← mul_assoc, hinv', one_mul]
      abel

omit [Algebra ℝ A] in
/-- A sum against a symmetric matrix is a trace. -/
theorem sum_inverse_eq_trace (hs : ginvᵀ = ginv) (M : Matrix (Fin n) (Fin n) A) :
    ∑ b, ∑ e, ginv b e * M b e = Matrix.trace (ginv * M) := by
  have h : ∀ i j, ginv i j = ginv j i := by
    intro i j
    have := congrFun (congrFun hs j) i
    rwa [Matrix.transpose_apply] at this
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => by rw [h b e]

/-- Taking the trace with the inverse metric commutes with the covariant derivative. -/
theorem trace_nablaLow (hg : gᵀ = g) (hinv : g * ginv = 1) (hc : Compatible δ Γ g)
    (d : Fin n) (S : Matrix (Fin n) (Fin n) A) :
    ∑ b, ∑ e, ginv b e * nablaLow δ Γ d S b e = δ d (∑ b, ∑ e, ginv b e * S b e) := by
  have hs := inverse_symm g ginv hg hinv
  have ht : Matrix.trace (ginv * S * Γ d) = Matrix.trace (Γ d * ginv * S) := by
    rw [Matrix.trace_mul_comm, mul_assoc]
  rw [sum_inverse_eq_trace ginv hs, sum_inverse_eq_trace ginv hs, map_trace, dMat_mul,
    dMat_inverse δ Γ g ginv hinv hc d]
  simp only [nablaLow, mul_sub, sub_mul, neg_mul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_neg, ← mul_assoc, ht]
  abel

/-! ## Contracting the second Bianchi identity -/

/-- Summing the upper index of the Riemann tensor against a lower one commutes with the
covariant derivative. The result is the covariant derivative of the Ricci tensor. -/
theorem trace_nablaForm (e d b : Fin n) :
    ∑ a, nablaForm δ Γ e (curvature δ Γ) a d a b = nablaLow δ Γ e (ricci δ Γ) b d := by
  have h1 : ∑ a, δ e (curvature δ Γ a d a b) = δ e (ricci δ Γ b d) := by
    simp [ricci, map_sum]
  have h2 : ∑ a, (∑ f, (Γ e) f a • curvature δ Γ f d) a b
      = ∑ a, (Γ e * curvature δ Γ a d) a b := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    exact Finset.sum_comm
  have h3 : ∑ a, (curvature δ Γ a d * Γ e) a b = ((Γ e)ᵀ * ricci δ Γ) b d := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ricci, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  have h5 : ∑ a, (∑ f, (Γ e) f d • curvature δ Γ a f) a b = (ricci δ Γ * Γ e) b d := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, ricci,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  simp only [nablaForm, gaugeD, nablaLow, Matrix.sub_apply, Matrix.add_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, dMat_apply, h1, h2, h3, h5]
  ring

/-- The covariant derivative of the curvature changes sign when the two directions of the
curvature are swapped. -/
theorem nablaForm_curvature_antisymm (x e a : Fin n) :
    nablaForm δ Γ x (curvature δ Γ) e a = -nablaForm δ Γ x (curvature δ Γ) a e := by
  have h1 : ∀ f, curvature δ Γ f a = -curvature δ Γ a f := fun f => curvature_antisymm δ Γ f a
  have h2 : ∀ f, curvature δ Γ e f = -curvature δ Γ f e := fun f => curvature_antisymm δ Γ e f
  simp only [nablaForm, gaugeD]
  rw [curvature_antisymm δ Γ e a]
  simp only [h1, h2, dMat_neg, mul_neg, neg_mul, smul_neg, Finset.sum_neg_distrib]
  abel

/-- The same contraction as `trace_nablaForm`, taken on the other direction index. -/
theorem trace_nablaForm_swapped (x e b : Fin n) :
    ∑ a, nablaForm δ Γ x (curvature δ Γ) e a a b = -nablaLow δ Γ x (ricci δ Γ) b e := by
  rw [← trace_nablaForm δ Γ x e b, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [nablaForm_curvature_antisymm δ Γ x e a, Matrix.neg_apply]

/-- **The second Bianchi identity, contracted once.** -/
theorem contracted_once (hδ : Commuting δ) (htf : TorsionFree Γ) (b d e : Fin n) :
    nablaLow δ Γ e (ricci δ Γ) b d - nablaLow δ Γ d (ricci δ Γ) b e
      + ∑ a, nablaForm δ Γ a (curvature δ Γ) d e a b = 0 := by
  have h : ∑ a, (nablaForm δ Γ e (curvature δ Γ) a d + nablaForm δ Γ a (curvature δ Γ) d e
      + nablaForm δ Γ d (curvature δ Γ) e a) a b = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [second_bianchi δ Γ hδ htf a d e]; rfl
  simp only [Matrix.add_apply, Finset.sum_add_distrib] at h
  rw [trace_nablaForm, trace_nablaForm_swapped] at h
  rw [← h]; ring

/-- With its first index lowered, the covariant derivative of the Riemann tensor is still
antisymmetric in its first two indices. -/
theorem lowered_nablaForm_antisymm (hδ : Commuting δ) (hg : gᵀ = g) (hc : Compatible δ Γ g)
    (x d e : Fin n) :
    (g * nablaForm δ Γ x (curvature δ Γ) d e)ᵀ
      = -(g * nablaForm δ Γ x (curvature δ Γ) d e) := by
  have hN : ∀ c d, (g * curvature δ Γ c d)ᵀ = -(g * curvature δ Γ c d) :=
    lowered_curvature_antisymm δ Γ g hδ hg hc
  simp only [nablaForm, Matrix.mul_sub, Finset.mul_sum, Matrix.mul_smul, lower_gaugeD δ Γ g hc,
    transpose_sub, transpose_sum, transpose_smul, hN, nablaLow_antisymm δ Γ x _ (hN d e),
    smul_neg, Finset.sum_neg_distrib]
  abel

/-- With its second index raised, the covariant derivative of the Riemann tensor is
antisymmetric in its two upper indices. -/
theorem raised_nablaForm_antisymm (hδ : Commuting δ) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (hc : Compatible δ Γ g) (x d e : Fin n) :
    (nablaForm δ Γ x (curvature δ Γ) d e * ginv)ᵀ
      = -(nablaForm δ Γ x (curvature δ Γ) d e * ginv) := by
  have hinv' := inverse_left g ginv hinv
  have hs := inverse_symm g ginv hg hinv
  have hN := lowered_nablaForm_antisymm δ Γ g hδ hg hc x d e
  have hX : nablaForm δ Γ x (curvature δ Γ) d e * ginv
      = ginv * (g * nablaForm δ Γ x (curvature δ Γ) d e) * ginv := by
    rw [← mul_assoc, hinv', one_mul]
  rw [hX, transpose_mul, transpose_mul, hN, hs]
  simp only [mul_neg, neg_mul, mul_assoc]

/-- **The contracted Bianchi identity.** The divergence of the Ricci tensor is half the
derivative of the scalar curvature. -/
theorem contracted_bianchi (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (d : Fin n) :
    divergence δ Γ ginv (ricci δ Γ) d = (1 / 2 : ℝ) • δ d (scalar δ Γ ginv) := by
  have hS2 : ∑ b, ∑ e, ginv b e * nablaLow δ Γ d (ricci δ Γ) b e = δ d (scalar δ Γ ginv) :=
    trace_nablaLow δ Γ g ginv hg hinv hc d (ricci δ Γ)
  have hA : ∀ a, ∑ b, ∑ e, ginv b e * nablaForm δ Γ a (curvature δ Γ) d e a b
      = ∑ b, ginv b a * nablaLow δ Γ a (ricci δ Γ) b d := by
    intro a
    have s2 : ∀ e, (nablaForm δ Γ a (curvature δ Γ) d e * ginv) a e
        = -(nablaForm δ Γ a (curvature δ Γ) d e * ginv) e a := by
      intro e
      have := congrFun (congrFun (raised_nablaForm_antisymm δ Γ g ginv hδ hg hinv hc a d e) e) a
      rwa [Matrix.transpose_apply, Matrix.neg_apply] at this
    calc ∑ b, ∑ e, ginv b e * nablaForm δ Γ a (curvature δ Γ) d e a b
        = ∑ e, (nablaForm δ Γ a (curvature δ Γ) d e * ginv) a e := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun b _ => mul_comm _ _
      _ = ∑ e, -(nablaForm δ Γ a (curvature δ Γ) d e * ginv) e a :=
          Finset.sum_congr rfl fun e _ => s2 e
      _ = -∑ e, ∑ b, nablaForm δ Γ a (curvature δ Γ) d e e b * ginv b a := by
          simp only [Matrix.mul_apply, Finset.sum_neg_distrib]
      _ = -∑ b, (∑ e, nablaForm δ Γ a (curvature δ Γ) d e e b) * ginv b a := by
          rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      _ = -∑ b, (-nablaLow δ Γ a (ricci δ Γ) b d) * ginv b a := by
          simp only [trace_nablaForm_swapped]
      _ = ∑ b, ginv b a * nablaLow δ Γ a (ricci δ Γ) b d := by
          simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
          exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hS3 : ∑ b, ∑ e, ginv b e * ∑ a, nablaForm δ Γ a (curvature δ Γ) d e a b
      = divergence δ Γ ginv (ricci δ Γ) d := by
    calc ∑ b, ∑ e, ginv b e * ∑ a, nablaForm δ Γ a (curvature δ Γ) d e a b
        = ∑ b, ∑ e, ∑ a, ginv b e * nablaForm δ Γ a (curvature δ Γ) d e a b := by
          simp only [Finset.mul_sum]
      _ = ∑ b, ∑ a, ∑ e, ginv b e * nablaForm δ Γ a (curvature δ Γ) d e a b :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ e, ginv b e * nablaForm δ Γ a (curvature δ Γ) d e a b := Finset.sum_comm
      _ = ∑ a, ∑ b, ginv b a * nablaLow δ Γ a (ricci δ Γ) b d :=
          Finset.sum_congr rfl fun a _ => hA a
      _ = divergence δ Γ ginv (ricci δ Γ) d := Finset.sum_comm
  have h : ∑ b, ∑ e, ginv b e * (nablaLow δ Γ e (ricci δ Γ) b d
      - nablaLow δ Γ d (ricci δ Γ) b e
      + ∑ a, nablaForm δ Γ a (curvature δ Γ) d e a b) = 0 := by
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun e _ => ?_
    rw [contracted_once δ Γ hδ htf b d e, mul_zero]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  rw [hS2, hS3] at h
  have hD : ∑ b, ∑ e, ginv b e * nablaLow δ Γ e (ricci δ Γ) b d
      = divergence δ Γ ginv (ricci δ Γ) d := rfl
  rw [hD] at h
  have h2 : (2 : ℝ) • divergence δ Γ ginv (ricci δ Γ) d = δ d (scalar δ Γ ginv) := by
    rw [two_smul]; linear_combination h
  calc divergence δ Γ ginv (ricci δ Γ) d
      = (1 / 2 : ℝ) • ((2 : ℝ) • divergence δ Γ ginv (ricci δ Γ) d) := by
        rw [smul_smul]; norm_num
    _ = (1 / 2 : ℝ) • δ d (scalar δ Γ ginv) := by rw [h2]

/-- **The contracted Bianchi identity of any metric.** Take a symmetric metric with an inverse
and use its own connection, given by Christoffel's formula. Nothing else is assumed. -/
theorem contracted_bianchi_of_metric (hδ : Commuting δ) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (d : Fin n) :
    divergence δ (leviCivita δ g ginv) ginv (ricci δ (leviCivita δ g ginv)) d
      = (1 / 2 : ℝ) • δ d (scalar δ (leviCivita δ g ginv) ginv) :=
  contracted_bianchi δ (leviCivita δ g ginv) g ginv hδ (leviCivita_torsion_free δ g ginv hg)
    hg hinv (leviCivita_compatible δ g ginv hg hinv) d

/-! ## Einstein's tensor -/

theorem dMat_smul_real (D : Derivation ℝ A A) (r : ℝ) (M : Matrix (Fin n) (Fin n) A) :
    dMat D (r • M) = r • dMat D M := by
  ext i j; simp

theorem nablaLow_smul_real (e : Fin n) (r : ℝ) (S : Matrix (Fin n) (Fin n) A) :
    nablaLow δ Γ e (r • S) = r • nablaLow δ Γ e S := by
  simp only [nablaLow, dMat_smul_real, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem divergence_add (S T : Matrix (Fin n) (Fin n) A) (d : Fin n) :
    divergence δ Γ ginv (S + T) d = divergence δ Γ ginv S d + divergence δ Γ ginv T d := by
  simp only [divergence, nablaLow_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem divergence_sub (S T : Matrix (Fin n) (Fin n) A) (d : Fin n) :
    divergence δ Γ ginv (S - T) d = divergence δ Γ ginv S d - divergence δ Γ ginv T d := by
  simp only [divergence, nablaLow_sub, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem divergence_smul_real (r : ℝ) (S : Matrix (Fin n) (Fin n) A) (d : Fin n) :
    divergence δ Γ ginv (r • S) d = r • divergence δ Γ ginv S d := by
  simp only [divergence, nablaLow_smul_real, Matrix.smul_apply, mul_smul_comm, Finset.smul_sum]

/-- A constant factor can be pulled out of a divergence. Constant means that every partial
derivative of the factor is zero. -/
theorem divergence_smul_const (k : A) (hk : ∀ e, δ e k = 0) (T : Matrix (Fin n) (Fin n) A)
    (d : Fin n) : divergence δ Γ ginv (k • T) d = k * divergence δ Γ ginv T d := by
  simp only [divergence, nablaLow_smul, hk, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring

/-- The divergence of a function times the metric is the derivative of the function. -/
theorem divergence_smul_metric (hg : gᵀ = g) (hinv : g * ginv = 1) (hc : Compatible δ Γ g)
    (φ : A) (d : Fin n) : divergence δ Γ ginv (φ • g) d = δ d φ := by
  have hinv' := inverse_left g ginv hinv
  have hs : ∀ i j, ginv i j = ginv j i := by
    intro i j
    have := congrFun (congrFun (inverse_symm g ginv hg hinv) j) i
    rwa [Matrix.transpose_apply] at this
  simp only [divergence, nablaLow_smul, nablaLow_metric δ Γ g hc, smul_zero, add_zero,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have h : ∀ e, ∑ b, ginv b e * (δ e φ * g b d) = δ e φ * (ginv * g) e d := by
    intro e
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hs b e]; ring
  simp only [h, hinv', Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Einstein's tensor: the Ricci tensor minus half the scalar curvature times the metric. -/
noncomputable def einstein : Matrix (Fin n) (Fin n) A :=
  ricci δ Γ - ((1 / 2 : ℝ) • scalar δ Γ ginv) • g

/-- Einstein's tensor is symmetric. -/
theorem einstein_symm (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) :
    (einstein δ Γ g ginv)ᵀ = einstein δ Γ g ginv := by
  have hR : (ricci δ Γ)ᵀ = ricci δ Γ := by
    ext b d
    exact ricci_symm δ Γ g ginv hδ htf hg hinv hc d b
  rw [einstein, transpose_sub, transpose_smul, hR, hg]

/-- **Einstein's tensor is conserved.** Its divergence is zero. This is an identity. It holds
for every metric, whatever the matter does. -/
theorem einstein_tensor_conserved (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (d : Fin n) :
    divergence δ Γ ginv (einstein δ Γ g ginv) d = 0 := by
  rw [einstein, divergence_sub, contracted_bianchi δ Γ g ginv hδ htf hg hinv hc,
    divergence_smul_metric δ Γ g ginv hg hinv hc, Derivation.map_smul, sub_self]

/-- Einstein's tensor plus a constant times the metric is conserved too. The constant is the
cosmological constant. -/
theorem einstein_tensor_with_cosmological_constant_conserved (hδ : Commuting δ)
    (htf : TorsionFree Γ) (hg : gᵀ = g) (hinv : g * ginv = 1) (hc : Compatible δ Γ g)
    (Λ : A) (hΛ : ∀ e, δ e Λ = 0) (d : Fin n) :
    divergence δ Γ ginv (einstein δ Γ g ginv + Λ • g) d = 0 := by
  rw [divergence_add, einstein_tensor_conserved δ Γ g ginv hδ htf hg hinv hc,
    divergence_smul_metric δ Γ g ginv hg hinv hc, hΛ, add_zero]

/-- **Einstein's tensor of any metric is conserved.** Take a symmetric metric with an
inverse and use its own connection, given by Christoffel's formula. Then Einstein's tensor has
zero divergence. Nothing is assumed beyond the metric. -/
theorem einstein_tensor_of_metric_conserved (hδ : Commuting δ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (d : Fin n) :
    divergence δ (leviCivita δ g ginv) ginv
      (einstein δ (leviCivita δ g ginv) g ginv) d = 0 :=
  einstein_tensor_conserved δ (leviCivita δ g ginv) g ginv hδ
    (leviCivita_torsion_free δ g ginv hg) hg hinv (leviCivita_compatible δ g ginv hg hinv) d

/-- **Only Einstein's combination is conserved.** Take a number `a` times the Ricci tensor
plus a function `φ` times the metric. Its divergence is zero exactly when `φ` plus `a / 2`
times the scalar curvature is constant. So the conserved tensors of this shape are the
multiples of Einstein's tensor, plus a constant times the metric. -/
theorem conserved_iff (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (a : ℝ) (φ : A) :
    (∀ d, divergence δ Γ ginv (a • ricci δ Γ + φ • g) d = 0)
      ↔ ∀ d, δ d (φ + (a / 2) • scalar δ Γ ginv) = 0 := by
  have key : ∀ d, divergence δ Γ ginv (a • ricci δ Γ + φ • g) d
      = δ d (φ + (a / 2) • scalar δ Γ ginv) := by
    intro d
    rw [divergence_add, divergence_smul_real, contracted_bianchi δ Γ g ginv hδ htf hg hinv hc,
      divergence_smul_metric δ Γ g ginv hg hinv hc, map_add, Derivation.map_smul, smul_smul,
      add_comm]
    congr 2
    ring
  simp only [key]

/-! ## The last step of Jacobson's argument -/

/-- **The cosmological constant step, given the contracted Bianchi identity.** Suppose the
Ricci tensor plus an unknown function `f` times the metric equals a constant `k` times a
conserved tensor `T`. Then `f` plus half the scalar curvature has zero derivative in every
direction. This version takes the contracted Bianchi identity as an assumption. -/
theorem cosmological_constant_step_of_contracted_bianchi (hg : gᵀ = g) (hinv : g * ginv = 1)
    (hc : Compatible δ Γ g)
    (hB : ∀ d, divergence δ Γ ginv (ricci δ Γ) d = (1 / 2 : ℝ) • δ d (scalar δ Γ ginv))
    (f k : A) (hk : ∀ e, δ e k = 0) (T : Matrix (Fin n) (Fin n) A)
    (hT : ∀ d, divergence δ Γ ginv T d = 0)
    (h : ∀ b d, ricci δ Γ b d + f * g b d = k * T b d) (d : Fin n) :
    δ d (f + (1 / 2 : ℝ) • scalar δ Γ ginv) = 0 := by
  have hm : ricci δ Γ + f • g = k • T := by
    ext b d
    simpa using h b d
  have h1 : divergence δ Γ ginv (ricci δ Γ + f • g) d = divergence δ Γ ginv (k • T) d := by
    rw [hm]
  rw [divergence_add, hB, divergence_smul_metric δ Γ g ginv hg hinv hc,
    divergence_smul_const δ Γ ginv k hk, hT, mul_zero] at h1
  rw [map_add, Derivation.map_smul, add_comm]
  exact h1

/-- **The cosmological constant step.** This is the last step of Jacobson's argument. Suppose
the Ricci tensor plus an unknown function `f` times the metric equals a constant `k` times a
conserved tensor `T`. Then `f` plus half the scalar curvature has zero derivative in every
direction. The Bianchi identity is not assumed here. It is proved above. -/
theorem cosmological_constant_step (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g)
    (f k : A) (hk : ∀ e, δ e k = 0) (T : Matrix (Fin n) (Fin n) A)
    (hT : ∀ d, divergence δ Γ ginv T d = 0)
    (h : ∀ b d, ricci δ Γ b d + f * g b d = k * T b d) (d : Fin n) :
    δ d (f + (1 / 2 : ℝ) • scalar δ Γ ginv) = 0 :=
  cosmological_constant_step_of_contracted_bianchi δ Γ g ginv hg hinv hc
    (contracted_bianchi δ Γ g ginv hδ htf hg hinv hc) f k hk T hT h d

/-- **Einstein's equation with a cosmological constant.** Under the same assumptions there is
a constant `Λ` with Einstein's tensor plus `Λ` times the metric equal to `k` times `T`. -/
theorem einstein_equation_with_cosmological_constant (hδ : Commuting δ) (htf : TorsionFree Γ)
    (hg : gᵀ = g) (hinv : g * ginv = 1) (hc : Compatible δ Γ g)
    (f k : A) (hk : ∀ e, δ e k = 0) (T : Matrix (Fin n) (Fin n) A)
    (hT : ∀ d, divergence δ Γ ginv T d = 0)
    (h : ∀ b d, ricci δ Γ b d + f * g b d = k * T b d) :
    ∃ Λ : A, (∀ e, δ e Λ = 0) ∧ einstein δ Γ g ginv + Λ • g = k • T := by
  refine ⟨f + (1 / 2 : ℝ) • scalar δ Γ ginv,
    cosmological_constant_step δ Γ g ginv hδ htf hg hinv hc f k hk T hT h, ?_⟩
  have hm : ricci δ Γ + f • g = k • T := by
    ext b d
    simpa using h b d
  rw [← hm, einstein, add_smul]
  abel

/-! ## The Riemann tensor in terms of the metric, and the weak-field limit -/

/-- The lowered Riemann tensor, written with the lowered connection symbols. -/
theorem lowered_curvature_eq (hc : Compatible δ Γ g) (c d : Fin n) :
    g * curvature δ Γ c d = dMat (δ c) (g * Γ d) - dMat (δ d) (g * Γ c)
      + (Γ d)ᵀ * g * Γ c - (Γ c)ᵀ * g * Γ d := by
  simp only [curvature, dMat_mul, hc c, hc d]
  noncomm_ring

/-- **The Riemann tensor in terms of the metric.** With all indices down, the Riemann tensor
is half a combination of four second derivatives of the metric, plus a part that is a product
of two connection symbols. This is exact. -/
theorem lowered_curvature_formula (hδ : Commuting δ) (hg : gᵀ = g) (htf : TorsionFree Γ)
    (hc : Compatible δ Γ g) (a b c d : Fin n) :
    (g * curvature δ Γ c d) a b
      = (1 / 2 : ℝ) • (δ b (δ c (g a d)) + δ a (δ d (g b c)) - δ a (δ c (g b d))
          - δ b (δ d (g a c)))
        + ((Γ d)ᵀ * g * Γ c - (Γ c)ᵀ * g * Γ d) a b := by
  have hs : ∀ i j, g i j = g j i := by
    intro i j
    have := congrFun (congrFun hg j) i
    rwa [Matrix.transpose_apply] at this
  have e1 : (dMat (δ c) (g * Γ d)) a b
      = (1 / 2 : ℝ) • (δ c (δ d (g a b)) + δ c (δ b (g a d)) - δ c (δ a (g d b))) := by
    rw [dMat_apply, lowered_symbols δ Γ g hg htf hc d a b, Derivation.map_smul, map_sub,
      map_add]
  have e2 : (dMat (δ d) (g * Γ c)) a b
      = (1 / 2 : ℝ) • (δ d (δ c (g a b)) + δ d (δ b (g a c)) - δ d (δ a (g c b))) := by
    rw [dMat_apply, lowered_symbols δ Γ g hg htf hc c a b, Derivation.map_smul, map_sub,
      map_add]
  rw [lowered_curvature_eq δ Γ g hc c d]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  rw [e1, e2, hδ c d (g a b), hδ c b (g a d), hδ c a (g d b), hδ d b (g a c),
    hδ d a (g c b), hs d b, hs c b]
  simp only [smul_add, smul_sub]
  abel

omit [Algebra ℝ A] in
/-- The part of the Riemann tensor that is a product of two connection symbols is of second
order: if every symbol lies in an ideal `I`, this part lies in `I * I`. -/
theorem quadratic_part_mem (I : Ideal A) (hΓ : ∀ c a b, (Γ c) a b ∈ I) (a b c d : Fin n) :
    ((Γ d)ᵀ * g * Γ c - (Γ c)ᵀ * g * Γ d) a b ∈ I * I := by
  have h : ∀ c d : Fin n, ((Γ d)ᵀ * g * Γ c) a b ∈ I * I := by
    intro c d
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Ideal.sum_mem _ fun f _ => Ideal.sum_mem _ fun e _ => ?_
    exact Ideal.mul_mem_mul (Ideal.mul_mem_right (g e f) I (hΓ d e a)) (hΓ c f b)
  rw [Matrix.sub_apply]
  exact Ideal.sub_mem _ (h c d) (h d c)

/-- If an ideal contains every first derivative of the metric, it contains every symbol of
the Levi-Civita connection. -/
theorem leviCivita_mem (I : Ideal A) (hI : ∀ c a b, δ c (g a b) ∈ I) (c a b : Fin n) :
    leviCivita δ g ginv c a b ∈ I := by
  simp only [leviCivita]
  rw [Algebra.smul_def]
  refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun e _ => Ideal.mul_mem_left _ _ ?_)
  exact Ideal.sub_mem _ (Ideal.add_mem _ (hI c e b) (hI b e c)) (hI e c b)

/-- **The Riemann tensor to first order.** Let the ideal `I` contain every first derivative
of the metric. Then the Riemann tensor equals half a combination of four second derivatives
of the metric, up to terms in `I * I`. Those are terms with two first derivatives as
factors. `small_field_riemann` meets the assumptions with the flat metric plus `ε h` for any
symmetric `h`. -/
theorem riemann_to_first_order (hδ : Commuting δ) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (htf : TorsionFree Γ) (hc : Compatible δ Γ g) (I : Ideal A)
    (hI : ∀ c a b, δ c (g a b) ∈ I) (a b c d : Fin n) :
    (g * curvature δ Γ c d) a b
      - (1 / 2 : ℝ) • (δ b (δ c (g a d)) + δ a (δ d (g b c)) - δ a (δ c (g b d))
          - δ b (δ d (g a c))) ∈ I * I := by
  have hΓ : ∀ c a b, (Γ c) a b ∈ I := by
    intro c a b
    rw [leviCivita_unique δ Γ g ginv hg hinv htf hc c]
    exact leviCivita_mem δ g ginv I hI c a b
  rw [lowered_curvature_formula δ Γ g hδ hg htf hc a b c d, add_sub_cancel_left]
  exact quadratic_part_mem Γ g I hΓ a b c d

/-- **The weak-field Riemann tensor.** Let the metric be a constant background plus a field
`h`, so that the two have the same derivatives. Then the Riemann tensor is the weak-field
expression in `h`, up to terms with two first derivatives of `h` as factors. -/
theorem weak_field_riemann (hδ : Commuting δ) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (htf : TorsionFree Γ) (hc : Compatible δ Γ g) (h : Matrix (Fin n) (Fin n) A)
    (hbg : ∀ c a b, δ c (g a b) = δ c (h a b)) (I : Ideal A)
    (hI : ∀ c a b, δ c (h a b) ∈ I) (a b c d : Fin n) :
    (g * curvature δ Γ c d) a b
      - (1 / 2 : ℝ) • (δ b (δ c (h a d)) + δ a (δ d (h b c)) - δ a (δ c (h b d))
          - δ b (δ d (h a c))) ∈ I * I := by
  have h1 := riemann_to_first_order δ Γ g ginv hδ hg hinv htf hc I
    (fun c a b => by rw [hbg]; exact hI c a b) a b c d
  simpa only [hbg] using h1

/-- **One wave.** Let the field be a constant pattern `H` times a wave `φ`. Let two
derivatives of the wave, along `μ` and `ν`, give back the wave times `-(k μ * k ν)`. Then the
weak-field expression is the first-order curvature `riemann` that the file on forces starts
from, times the wave. -/
theorem wave_riemann (δ₄ : Fin 4 → Derivation ℝ A A) (k : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ)
    (φ : A) (hφ : ∀ μ ν, δ₄ μ (δ₄ ν φ) = (-(k μ * k ν)) • φ) (a b c d : Fin 4) :
    (1 / 2 : ℝ) • (δ₄ b (δ₄ c (H a d • φ)) + δ₄ a (δ₄ d (H b c • φ)) - δ₄ a (δ₄ c (H b d • φ))
        - δ₄ b (δ₄ d (H a c • φ)))
      = Forces.riemann k H a b c d • φ := by
  simp only [Derivation.map_smul, hφ, smul_smul, ← add_smul, ← sub_smul,
    Forces.riemann]
  congr 1
  ring

/-- **The curvature that the weak-field equation starts from is the true one, to first
order.** In four dimensions, let the metric be a constant background plus one wave
`H • φ`. Then the Riemann tensor of the metric equals the first-order curvature `riemann` of
the file on forces, times the wave, up to terms with two first derivatives of the wave as
factors. -/
theorem weak_field_wave (δ₄ : Fin 4 → Derivation ℝ A A)
    (Γ₄ : Fin 4 → Matrix (Fin 4) (Fin 4) A) (g₄ ginv₄ : Matrix (Fin 4) (Fin 4) A)
    (hδ : Commuting δ₄) (hg : g₄ᵀ = g₄) (hinv : g₄ * ginv₄ = 1) (htf : TorsionFree Γ₄)
    (hc : Compatible δ₄ Γ₄ g₄) (k : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ) (φ : A)
    (hφ : ∀ μ ν, δ₄ μ (δ₄ ν φ) = (-(k μ * k ν)) • φ)
    (hbg : ∀ c a b, δ₄ c (g₄ a b) = δ₄ c (H a b • φ)) (I : Ideal A)
    (hI : ∀ c, δ₄ c φ ∈ I) (a b c d : Fin 4) :
    (g₄ * curvature δ₄ Γ₄ c d) a b - Forces.riemann k H a b c d • φ ∈ I * I := by
  have hI' : ∀ c a b, δ₄ c ((Matrix.of fun a b => H a b • φ) a b) ∈ I := by
    intro c a b
    rw [Matrix.of_apply, Derivation.map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (hI c)
  have h1 := weak_field_riemann δ₄ Γ₄ g₄ ginv₄ hδ hg hinv htf hc
    (Matrix.of fun a b => H a b • φ) (fun c a b => by rw [hbg, Matrix.of_apply]) I hI' a b c d
  simp only [Matrix.of_apply] at h1
  rwa [wave_riemann δ₄ k H φ hφ a b c d] at h1

/-! ## Einstein's tensor to first order -/

omit [Algebra ℝ A] in
/-- Bookkeeping for first-order statements. If `p` agrees with `p₀` up to first order and `X`
agrees with `X₁` up to second order, and `X` itself is of first order, then the products
agree up to second order. -/
theorem mul_sub_mul_mem (J : Ideal A) {p p₀ X X₁ : A} (hp : p - p₀ ∈ J)
    (hX : X - X₁ ∈ J * J) (hXJ : X ∈ J) : p * X - p₀ * X₁ ∈ J * J := by
  have h : p * X - p₀ * X₁ = p₀ * (X - X₁) + (p - p₀) * X := by ring
  rw [h]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hX) (Ideal.mul_mem_mul hp hXJ)

omit [Algebra ℝ A] in
/-- If `X` agrees with a first-order quantity up to second order, then `X` is of first
order. -/
theorem mem_of_sub_mem (J : Ideal A) {X X₁ : A} (hX : X - X₁ ∈ J * J) (h₁ : X₁ ∈ J) :
    X ∈ J := by
  have h : X = (X - X₁) + X₁ := by ring
  rw [h]
  exact Ideal.add_mem _ (Ideal.mul_le_right hX) h₁

/-- The Ricci tensor as a sum of the lowered Riemann tensor against the inverse metric. -/
theorem ricci_eq_sum_lowered (hinv : g * ginv = 1) (b d : Fin n) :
    ricci δ Γ b d = ∑ a, ∑ e, ginv a e * (g * curvature δ Γ a d) e b := by
  have hinv' := inverse_left g ginv hinv
  simp only [ricci]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_apply, ← mul_assoc, hinv', one_mul]

/-- The flat metric of special relativity, with entries in the algebra. -/
def flat : Matrix (Fin 4) (Fin 4) A := Matrix.of fun a b => algebraMap ℝ A (Forces.eta a b)

theorem flat_apply (a b : Fin 4) :
    (flat : Matrix (Fin 4) (Fin 4) A) a b = algebraMap ℝ A (Forces.eta a b) := rfl

/-- The flat metric is symmetric. -/
theorem eta_comm (a b : Fin 4) : Forces.eta a b = Forces.eta b a := by
  by_cases h : a = b
  · rw [h]
  · rw [Forces.eta_of_ne h, Forces.eta_of_ne (Ne.symm h)]

/-- The flat metric is its own inverse. -/
theorem flat_mul_flat : (flat : Matrix (Fin 4) (Fin 4) A) * flat = 1 := by
  refine Matrix.ext fun a b => ?_
  have h1 : ∑ e, Forces.eta a e * Forces.eta e b = if a = b then 1 else 0 := by
    fin_cases a <;> fin_cases b <;> simp [Forces.eta, Forces.sgn]
  rw [Matrix.mul_apply]
  simp only [flat_apply, ← map_mul, ← map_sum, h1, Matrix.one_apply]
  split_ifs <;> simp

omit [Algebra ℝ A] in
/-- **The inverse to first order.** If `E` is its own inverse and the product `N * E * N`
vanishes, then the inverse of `E + N` is `E - E * N * E`. -/
theorem first_order_inverse {E N : Matrix (Fin n) (Fin n) A} (hE : E * E = 1)
    (hN : N * E * N = 0) : (E + N) * (E - E * N * E) = 1 := by
  have h : (E + N) * (E - E * N * E) = E * E + N * E - E * E * N * E - N * E * N * E := by
    noncomm_ring
  rw [h, hE, one_mul, hN, zero_mul]
  abel

/-- Two matrices with the same factor `c` and any matrix between them: the product is zero when
`c * c = 0`. -/
theorem smul_mul_smul_zero {c : A} (hc : c * c = 0) (M E : Matrix (Fin n) (Fin n) A) :
    c • M * E * c • M = 0 := by
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, zero_smul]

/-- **The weak-field setting.** Four dimensions. The metric is the flat metric of special
relativity plus one wave. The wave is a constant symmetric pattern `H` times a function `φ`.
Two derivatives of `φ`, along `μ` and `ν`, give back `φ` times `-(k μ * k ν)`. Here `k` is
the wave vector. The ideal `J` collects the small quantities. It contains `φ` and its first
derivatives, so `J * J` holds the terms of second order. -/
structure WeakWave (δ₄ : Fin 4 → Derivation ℝ A A) (Γ₄ : Fin 4 → Matrix (Fin 4) (Fin 4) A)
    (g₄ ginv₄ : Matrix (Fin 4) (Fin 4) A) (k : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ) (φ : A)
    (J : Ideal A) : Prop where
  /-- Partial derivatives commute. -/
  commuting : Commuting δ₄
  /-- The connection is torsion free. -/
  torsion_free : TorsionFree Γ₄
  /-- The connection is compatible with the metric. -/
  compatible : Compatible δ₄ Γ₄ g₄
  /-- The metric has an inverse. -/
  inverse : g₄ * ginv₄ = 1
  /-- The metric is the flat one plus the wave. -/
  metric : ∀ a b, g₄ a b = algebraMap ℝ A (Forces.eta a b) + H a b • φ
  /-- The pattern of the wave is symmetric. -/
  symm : ∀ a b, H a b = H b a
  /-- Two derivatives of the wave give back the wave. -/
  wave : ∀ μ ν, δ₄ μ (δ₄ ν φ) = (-(k μ * k ν)) • φ
  /-- The wave is small. -/
  wave_small : φ ∈ J
  /-- So are its first derivatives. -/
  deriv_small : ∀ c, δ₄ c φ ∈ J

namespace WeakWave

variable {δ₄ : Fin 4 → Derivation ℝ A A} {Γ₄ : Fin 4 → Matrix (Fin 4) (Fin 4) A}
  {g₄ ginv₄ : Matrix (Fin 4) (Fin 4) A} {k : Fin 4 → ℝ} {H : Fin 4 → Fin 4 → ℝ} {φ : A}
  {J : Ideal A}

/-- A number times the wave is small. -/
theorem smul_mem (hw : WeakWave δ₄ Γ₄ g₄ ginv₄ k H φ J) (r : ℝ) : r • φ ∈ J := by
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ hw.wave_small

/-- The weak-field metric is symmetric. -/
theorem metric_symm (hw : WeakWave δ₄ Γ₄ g₄ ginv₄ k H φ J) : g₄ᵀ = g₄ := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.transpose_apply, hw.metric, hw.metric, hw.symm b a, eta_comm b a]

/-- **The Riemann tensor of the weak-field metric.** With all indices down it equals the
first-order curvature `riemann` of the file on forces, times the wave, up to second order. -/
theorem riemann_first_order (hw : WeakWave δ₄ Γ₄ g₄ ginv₄ k H φ J) (a b c d : Fin 4) :
    (g₄ * curvature δ₄ Γ₄ c d) a b - Forces.riemann k H a b c d • φ ∈ J * J :=
  weak_field_wave δ₄ Γ₄ g₄ ginv₄ hw.commuting hw.metric_symm hw.inverse hw.torsion_free
    hw.compatible k H φ hw.wave
    (fun c a b => by rw [hw.metric, map_add, Derivation.map_algebraMap, zero_add]) J
    hw.deriv_small a b c d

/-- The inverse metric is the flat one, up to first order. -/
theorem inverse_sub_mem (hw : WeakWave δ₄ Γ₄ g₄ ginv₄ k H φ J) (a e : Fin 4) :
    ginv₄ a e - algebraMap ℝ A (Forces.eta a e) ∈ J := by
  obtain ⟨hA, hh⟩ : ∃ M : Matrix (Fin 4) (Fin 4) A, M = Matrix.of fun a b => H a b • φ :=
    ⟨_, rfl⟩
  have hg : g₄ = flat + hA := by
    refine Matrix.ext fun a b => ?_
    rw [hw.metric a b, hh]
    rfl
  have h1 : (flat : Matrix (Fin 4) (Fin 4) A) = ginv₄ + flat * hA * ginv₄ := by
    calc (flat : Matrix (Fin 4) (Fin 4) A) = flat * (g₄ * ginv₄) := by
          rw [hw.inverse, mul_one]
      _ = (flat * flat + flat * hA) * ginv₄ := by rw [hg, ← mul_assoc, mul_add]
      _ = ginv₄ + flat * hA * ginv₄ := by rw [flat_mul_flat, add_mul, one_mul]
  have key : ginv₄ - flat = -(flat * hA * ginv₄) := by
    have h2 : ginv₄ - flat = ginv₄ - (ginv₄ + flat * hA * ginv₄) := by rw [← h1]
    rw [h2]
    abel
  have h3 : ginv₄ a e - algebraMap ℝ A (Forces.eta a e)
      = (ginv₄ - flat : Matrix (Fin 4) (Fin 4) A) a e := by
    rw [Matrix.sub_apply, flat_apply]
  rw [h3, key, Matrix.neg_apply, Ideal.neg_mem_iff, Matrix.mul_apply]
  refine Ideal.sum_mem _ fun y _ => Ideal.mul_mem_right _ _ ?_
  rw [Matrix.mul_apply]
  refine Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ ?_
  rw [hh, Matrix.of_apply]
  exact hw.smul_mem _

/-- **The Ricci tensor of the weak-field metric.** It equals the first-order Ricci tensor of
the file on forces, times the wave, up to second order. -/
theorem ricci_first_order (hw : WeakWave δ₄ Γ₄ g₄ ginv₄ k H φ J) (b d : Fin 4) :
    ricci δ₄ Γ₄ b d - Forces.ricci k H b d • φ ∈ J * J := by
  have hR := hw.riemann_first_order
  have e1 : Forces.ricci k H b d • φ
      = ∑ a, ∑ e, algebraMap ℝ A (Forces.eta a e) * (Forces.riemann k H e b a d • φ) := by
    simp only [Forces.ricci, Finset.sum_smul, Forces.eta]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left rfl, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    · intro e _ hne
      rw [ite_eq_right (Ne.symm hne), map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ a) h
  rw [ricci_eq_sum_lowered δ₄ Γ₄ g₄ ginv₄ hw.inverse b d, e1, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun e _ => ?_
  exact mul_sub_mul_mem J (hw.inverse_sub_mem a e) (hR e b a d)
    (mem_of_sub_mem J (hR e b a d) (hw.smul_mem _))

/-- **The scalar curvature of the weak-field metric.** It equals the first-order scalar
curvature of the file on forces, times the wave, up to second order. -/
theorem scalar_first_order (hw : WeakWave δ₄ Γ₄ g₄ ginv₄ k H φ J) :
    scalar δ₄ Γ₄ ginv₄ - Forces.scalar k H • φ ∈ J * J := by
  have hRic := hw.ricci_first_order
  have e1 : Forces.scalar k H • φ
      = ∑ b, ∑ d, algebraMap ℝ A (Forces.eta b d) * (Forces.ricci k H b d • φ) := by
    simp only [Forces.scalar, Finset.sum_smul, Forces.eta]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_left rfl, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    · intro d _ hne
      rw [ite_eq_right (Ne.symm hne), map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ b) h
  rw [scalar, e1, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun d _ => ?_
  exact mul_sub_mul_mem J (hw.inverse_sub_mem b d) (hRic b d)
    (mem_of_sub_mem J (hRic b d) (hw.smul_mem _))

/-- **Einstein's tensor to first order is the weak-field operator.** Take the flat metric
plus one small wave. Up to terms of second order, its Einstein tensor is the first-order
Einstein tensor of the file on forces, times the wave. That first-order tensor is the one
that the weak-field argument singles out. -/
theorem einstein_first_order (hw : WeakWave δ₄ Γ₄ g₄ ginv₄ k H φ J) (b d : Fin 4) :
    einstein δ₄ Γ₄ g₄ ginv₄ b d - Forces.einstein k H b d • φ ∈ J * J := by
  have hRic := hw.ricci_first_order b d
  have hS := hw.scalar_first_order
  have e1 : einstein δ₄ Γ₄ g₄ ginv₄ b d
      = ricci δ₄ Γ₄ b d - (1 / 2 : ℝ) • (g₄ b d * scalar δ₄ Γ₄ ginv₄) := by
    rw [einstein, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, smul_mul_assoc,
      mul_comm (scalar δ₄ Γ₄ ginv₄)]
  have e2 : Forces.einstein k H b d • φ = Forces.ricci k H b d • φ
      - (1 / 2 : ℝ) • (algebraMap ℝ A (Forces.eta b d) * (Forces.scalar k H • φ)) := by
    rw [Forces.einstein, sub_smul, ← Algebra.smul_def, smul_smul, smul_smul, mul_assoc]
  have h3 : g₄ b d * scalar δ₄ Γ₄ ginv₄
      - algebraMap ℝ A (Forces.eta b d) * (Forces.scalar k H • φ) ∈ J * J :=
    mul_sub_mul_mem J (by rw [hw.metric b d, add_sub_cancel_left]; exact hw.smul_mem _) hS
      (mem_of_sub_mem J hS (hw.smul_mem _))
  have h4 : ricci δ₄ Γ₄ b d - (1 / 2 : ℝ) • (g₄ b d * scalar δ₄ Γ₄ ginv₄)
      - (Forces.ricci k H b d • φ
        - (1 / 2 : ℝ) • (algebraMap ℝ A (Forces.eta b d) * (Forces.scalar k H • φ)))
      = (ricci δ₄ Γ₄ b d - Forces.ricci k H b d • φ)
        - (1 / 2 : ℝ) • (g₄ b d * scalar δ₄ Γ₄ ginv₄
          - algebraMap ℝ A (Forces.eta b d) * (Forces.scalar k H • φ)) := by
    rw [smul_sub]
    abel
  rw [e1, e2, h4]
  refine Ideal.sub_mem _ hRic ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ h3

/-- **Einstein's tensor to first order is the one spin-two field equation.** The file on
forces shows that a symmetric field with a conserved source has one possible field equation,
up to a factor. Half of that equation is Einstein's tensor to first order. -/
theorem einstein_first_order_candidate (hw : WeakWave δ₄ Γ₄ g₄ ginv₄ k H φ J) (b d : Fin 4) :
    einstein δ₄ Γ₄ g₄ ginv₄ b d
      - (1 / 2 * Forces.candidate 1 (-1) 1 (-1) 1 k H b d) • φ ∈ J * J := by
  rw [← Forces.einstein_eq_candidate k H hw.symm b d]
  exact hw.einstein_first_order b d

end WeakWave

/-! ## A model in which first order is exact -/

noncomputable section FirstOrderModel

/-- **First-order quantities.** A number plus a small wave. The wave `a cos θ + b sin θ` is
stored as the pair `(a, b)`, where `θ` is the phase. The product of two small waves is
dropped. That is what working to first order means. -/
abbrev FirstOrder : Type := TrivSqZeroExt ℝ (ℝ × ℝ)

/-- The derivative along the phase, as a linear map. It sends `a cos θ + b sin θ` to
`b cos θ - a sin θ`, and it sends numbers to zero. -/
def phaseDLin : FirstOrder →ₗ[ℝ] FirstOrder where
  toFun x := TrivSqZeroExt.inr (x.snd.2, -x.snd.1)
  map_add' x y := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · refine Prod.ext ?_ ?_
      · simp
      · simp [add_comm]
  map_smul' r x := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · refine Prod.ext ?_ ?_ <;> simp

theorem phaseDLin_apply (x : FirstOrder) :
    phaseDLin x = TrivSqZeroExt.inr (x.snd.2, -x.snd.1) := rfl

/-- The derivative along the phase. It obeys the product rule. -/
def phaseD : Derivation ℝ FirstOrder FirstOrder :=
  Derivation.mk' phaseDLin (by
    intro a b
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [phaseDLin_apply]
    · refine Prod.ext ?_ ?_
      · simp [phaseDLin_apply]
      · simp [phaseDLin_apply]
        ring)

theorem phaseD_apply (x : FirstOrder) :
    phaseD x = TrivSqZeroExt.inr (x.snd.2, -x.snd.1) := rfl

/-- The partial derivatives. The phase is `k 0 * x 0 + k 1 * x 1 + k 2 * x 2 + k 3 * x 3`, so
the derivative along coordinate `μ` is `k μ` times the derivative along the phase. -/
def waveD (k : Fin 4 → ℝ) (μ : Fin 4) : Derivation ℝ FirstOrder FirstOrder := k μ • phaseD

/-- The small wave `cos θ`. -/
def cosWave : FirstOrder := TrivSqZeroExt.inr (1, 0)

/-- The product of two small waves is dropped. -/
theorem cosWave_mul_cosWave : cosWave * cosWave = 0 := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [cosWave]
  · simp [cosWave]

/-- Two derivatives of the wave give back the wave. -/
theorem waveD_waveD_cosWave (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    waveD k μ (waveD k ν cosWave) = (-(k μ * k ν)) • cosWave := by
  simp only [waveD, Derivation.smul_apply, Derivation.map_smul, smul_smul]
  have h : phaseD (phaseD cosWave) = -cosWave := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [phaseD_apply, cosWave]
    · refine Prod.ext ?_ ?_ <;> simp [phaseD_apply, cosWave]
  rw [h, smul_neg, neg_smul, mul_comm]

/-- The partial derivatives of the model commute. -/
theorem waveD_commuting (k : Fin 4 → ℝ) : Commuting (waveD k) := by
  intro μ ν f
  simp only [waveD, Derivation.smul_apply, Derivation.map_smul, smul_smul, mul_comm]

/-- The small quantities: those with no number part. -/
def smallWaves : Ideal FirstOrder := RingHom.ker (TrivSqZeroExt.fstHom ℝ ℝ (ℝ × ℝ)).toRingHom

/-- A quantity is small exactly when its number part is zero. -/
theorem mem_smallWaves (x : FirstOrder) : x ∈ smallWaves ↔ x.fst = 0 := by
  rw [smallWaves, RingHom.mem_ker]
  rfl

/-- In this model the terms of second order are exactly zero. -/
theorem smallWaves_mul_smallWaves : smallWaves * smallWaves = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [mem_smallWaves] at hx hy
  rw [Ideal.mem_bot]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [hx, hy]
  · simp [hx, hy]

/-- In the model the product of two small quantities is zero. -/
theorem small_mul_small {x y : FirstOrder} (hx : x ∈ smallWaves) (hy : y ∈ smallWaves) :
    x * y = 0 := by
  have h := Ideal.mul_mem_mul hx hy
  rwa [smallWaves_mul_smallWaves, Ideal.mem_bot] at h

/-- Every derivative in the model is small. -/
theorem waveD_mem_smallWaves (k : Fin 4 → ℝ) (c : Fin 4) (f : FirstOrder) :
    waveD k c f ∈ smallWaves := by
  rw [mem_smallWaves]
  simp [waveD, Derivation.smul_apply, phaseD_apply]

/-- The model does not collapse: the wave is not zero. -/
theorem cosWave_ne_zero : cosWave ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : FirstOrder => x.snd.1) h
  simp [cosWave] at h1

/-- The metric: the flat one plus the pattern `H` times the wave. -/
def waveMetric (H : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) FirstOrder :=
  flat + cosWave • (Matrix.of H).map (algebraMap ℝ FirstOrder)

/-- Its inverse: the flat one minus the wave part with both indices raised. -/
def waveInverse (H : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) FirstOrder :=
  flat - flat * (cosWave • (Matrix.of H).map (algebraMap ℝ FirstOrder)) * flat

/-- The connection of the metric, from Christoffel's formula. -/
def waveConnection (k : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) FirstOrder :=
  leviCivita (waveD k) (waveMetric H) (waveInverse H)

/-- The entries of the metric of the model. -/
theorem waveMetric_apply (H : Fin 4 → Fin 4 → ℝ) (a b : Fin 4) :
    waveMetric H a b = algebraMap ℝ FirstOrder (Forces.eta a b) + H a b • cosWave :=
  congrArg (algebraMap ℝ FirstOrder (Forces.eta a b) + ·)
    ((mul_comm _ _).trans (Algebra.smul_def (H a b) cosWave).symm)

/-- `waveInverse` is the inverse of the metric of the model. -/
theorem waveMetric_inverse (H : Fin 4 → Fin 4 → ℝ) : waveMetric H * waveInverse H = 1 := by
  exact first_order_inverse flat_mul_flat (smul_mul_smul_zero cosWave_mul_cosWave _ _)

/-- The metric of the model is symmetric when the pattern is. -/
theorem waveMetric_symm (H : Fin 4 → Fin 4 → ℝ) (hH : ∀ a b, H a b = H b a) :
    (waveMetric H)ᵀ = waveMetric H := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.transpose_apply, waveMetric_apply, waveMetric_apply, hH b a, eta_comm b a]

/-- **The model is a weak-field setting.** Every assumption of the first-order theorems holds
in it, and the terms of second order are zero there. -/
theorem firstOrder_weakWave (k : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ)
    (hH : ∀ a b, H a b = H b a) :
    WeakWave (waveD k) (waveConnection k H) (waveMetric H) (waveInverse H) k H cosWave
      smallWaves where
  commuting := waveD_commuting k
  torsion_free := leviCivita_torsion_free (waveD k) (waveMetric H) (waveInverse H)
    (waveMetric_symm H hH)
  compatible := leviCivita_compatible (waveD k) (waveMetric H) (waveInverse H)
    (waveMetric_symm H hH) (waveMetric_inverse H)
  inverse := waveMetric_inverse H
  metric := waveMetric_apply H
  symm := hH
  wave := waveD_waveD_cosWave k
  wave_small := by
    rw [mem_smallWaves]
    simp [cosWave]
  deriv_small := fun c => waveD_mem_smallWaves k c cosWave

/-- **The first-order curvature of the file on forces is the true curvature.** Work to first
order, with the flat metric plus one small wave. Then the Riemann tensor of the metric is
exactly the expression `riemann` that the file on forces starts from, times the wave. -/
theorem firstOrder_riemann (k : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ)
    (hH : ∀ a b, H a b = H b a) (a b c d : Fin 4) :
    (waveMetric H * curvature (waveD k) (waveConnection k H) c d) a b
      = Forces.riemann k H a b c d • cosWave := by
  have h := (firstOrder_weakWave k H hH).riemann_first_order a b c d
  rwa [smallWaves_mul_smallWaves, Ideal.mem_bot, sub_eq_zero] at h

/-- **Einstein's tensor to first order.** With the flat metric plus one small wave, Einstein's
tensor is exactly the first-order Einstein tensor of the file on forces, times the wave. -/
theorem firstOrder_einstein (k : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ)
    (hH : ∀ a b, H a b = H b a) (b d : Fin 4) :
    einstein (waveD k) (waveConnection k H) (waveMetric H) (waveInverse H) b d
      = Forces.einstein k H b d • cosWave := by
  have h := (firstOrder_weakWave k H hH).einstein_first_order b d
  rwa [smallWaves_mul_smallWaves, Ideal.mem_bot, sub_eq_zero] at h

/-- **The one spin-two field equation is Einstein's.** The file on forces finds one possible
field equation for a symmetric field with a conserved source. To first order, half of it is
Einstein's tensor of the metric made from the flat one and the field. -/
theorem firstOrder_einstein_eq_candidate (k : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ)
    (hH : ∀ a b, H a b = H b a) (b d : Fin 4) :
    einstein (waveD k) (waveConnection k H) (waveMetric H) (waveInverse H) b d
      = (1 / 2 * Forces.candidate 1 (-1) 1 (-1) 1 k H b d) • cosWave := by
  rw [firstOrder_einstein k H hH b d, Forces.einstein_eq_candidate k H hH b d]

/-- **The weak-field operator is conserved because of the Bianchi identity.** The file on
forces checks by direct algebra that its first-order Einstein tensor has zero divergence.
Here the same fact follows from `einstein_tensor_conserved`, applied to the flat metric plus
one small wave. -/
theorem weak_field_conservation_from_bianchi (k : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ)
    (hH : ∀ a b, H a b = H b a) (d : Fin 4) :
    Forces.divergence k (Forces.einstein k H) d = 0 := by
  have hw := firstOrder_weakWave k H hH
  have hcons := einstein_tensor_conserved (waveD k) (waveConnection k H) (waveMetric H)
    (waveInverse H) hw.commuting hw.torsion_free hw.metric_symm hw.inverse hw.compatible d
  have hG := firstOrder_einstein k H hH
  have hGs : ∀ b d, einstein (waveD k) (waveConnection k H) (waveMetric H) (waveInverse H) b d
      ∈ smallWaves := by
    intro b d
    rw [hG]
    exact hw.smul_mem _
  have hΓs : ∀ c a b, waveConnection k H c a b ∈ smallWaves := fun c a b =>
    leviCivita_mem (waveD k) (waveMetric H) (waveInverse H) smallWaves
      (fun c a b => waveD_mem_smallWaves k c _) c a b
  have hP : ∀ r : ℝ, r • phaseD cosWave ∈ smallWaves := by
    intro r
    rw [mem_smallWaves]
    simp [phaseD_apply]
  have h1 : ∀ e b, nablaLow (waveD k) (waveConnection k H) e
      (einstein (waveD k) (waveConnection k H) (waveMetric H) (waveInverse H)) b d
      = (k e * Forces.einstein k H b d) • phaseD cosWave := by
    intro e b
    simp only [nablaLow, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, dMat_apply]
    rw [Finset.sum_eq_zero fun f _ => small_mul_small (hΓs e f b) (hGs f d),
      Finset.sum_eq_zero fun f _ => small_mul_small (hGs b f) (hΓs e f d), sub_zero, sub_zero,
      hG, waveD, Derivation.smul_apply, Derivation.map_smul, smul_smul]
  have h2 : ∀ b e, waveInverse H b e * ((k e * Forces.einstein k H b d) • phaseD cosWave)
      = (Forces.eta b e * (k e * Forces.einstein k H b d)) • phaseD cosWave := by
    intro b e
    have hz := small_mul_small (hw.inverse_sub_mem b e) (hP (k e * Forces.einstein k H b d))
    rw [sub_mul, sub_eq_zero] at hz
    rw [hz, ← Algebra.smul_def, smul_smul]
  have h3 : divergence (waveD k) (waveConnection k H) (waveInverse H)
      (einstein (waveD k) (waveConnection k H) (waveMetric H) (waveInverse H)) d
      = Forces.divergence k (Forces.einstein k H) d • phaseD cosWave := by
    simp only [divergence, h1, h2, Forces.divergence, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Finset.sum_eq_single b]
    · rw [Forces.eta, ite_eq_left rfl]
      ring
    · intro e _ hne
      rw [Forces.eta_of_ne (Ne.symm hne), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ b) h
  rw [h3] at hcons
  have h4 := congrArg (fun x : FirstOrder => x.snd.2) hcons
  simpa [phaseD_apply, cosWave] using h4

end FirstOrderModel

/-! ## The assumptions can be met -/

section Examples

open MvPolynomial

/-- Polynomials in `n` variables, with their usual partial derivatives, are an algebra of the
kind this file needs. The partial derivatives commute. -/
theorem polynomial_derivatives_commute (n : ℕ) :
    Commuting (fun i : Fin n =>
      (pderiv i : Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ))) := by
  intro i j f
  show pderiv i (pderiv j f) = pderiv j (pderiv i f)
  have h : ⁅(pderiv i : Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ)),
      (pderiv j : Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ))⁆ = 0 := by
    refine MvPolynomial.derivation_ext (R := ℝ) (σ := Fin n) (A := MvPolynomial (Fin n) ℝ)
      fun k => ?_
    have h1 : ∀ a b : Fin n, pderiv a (pderiv b (X k : MvPolynomial (Fin n) ℝ)) = 0 := by
      intro a b
      rw [pderiv_X]
      simp only [Pi.single_apply]
      split_ifs <;> simp
    rw [Derivation.commutator_apply, h1, h1]
    simp
  have h2 := DFunLike.congr_fun h f
  rw [Derivation.commutator_apply] at h2
  exact sub_eq_zero.mp h2

/-- The two coordinate derivatives on polynomials in two variables `x` and `y`. -/
noncomputable def planeD :
    Fin 2 → Derivation ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ) :=
  fun i => pderiv i

/-- A metric on the plane with polynomial entries: `dx² + 2x dx dy + (1 + x²) dy²`. It is the
hyperbolic plane in unusual coordinates. -/
noncomputable def hypMetric : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  !![1, X 0; X 0, 1 + X 0 ^ 2]

/-- The inverse of `hypMetric`. Its entries are polynomials too. -/
noncomputable def hypInverse : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  !![1 + X 0 ^ 2, -X 0; -X 0, 1]

/-- The connection of `hypMetric`, written out. -/
noncomputable def hypConnection : Fin 2 → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  ![!![-X 0, -X 0 ^ 2; 1, X 0], !![-X 0 ^ 2, -X 0 - X 0 ^ 3; X 0, X 0 ^ 2]]

/-- The two coordinate derivatives commute. -/
theorem planeD_commuting : Commuting planeD := polynomial_derivatives_commute 2

/-- The example metric is symmetric. -/
theorem hypMetric_symm : hypMetricᵀ = hypMetric := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [hypMetric]

/-- `hypInverse` is the inverse of the example metric. -/
theorem hypMetric_inverse : hypMetric * hypInverse = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [hypMetric, hypInverse, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The example connection is torsion free. -/
theorem hypConnection_torsion_free : TorsionFree hypConnection := by
  intro c a b
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [hypConnection]

/-- The example connection is compatible with the example metric. -/
theorem hypConnection_compatible : Compatible planeD hypConnection hypMetric := by
  intro c
  refine Matrix.ext fun a b => ?_
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [planeD, hypConnection, hypMetric, Matrix.mul_apply, Fin.sum_univ_two,
      Derivation.leibniz_pow] <;> ring

/-- The Ricci tensor of the example is minus the metric: constant curvature `-1`. -/
theorem hyp_ricci : ricci planeD hypConnection = -hypMetric := by
  refine Matrix.ext fun b d => ?_
  fin_cases b <;> fin_cases d <;>
    simp [ricci, curvature, planeD, hypConnection, hypMetric, Matrix.mul_apply,
      Fin.sum_univ_two, Derivation.leibniz_pow] <;> ring

/-- The scalar curvature of the example is `-2`, the value for the hyperbolic plane. -/
theorem hyp_scalar : scalar planeD hypConnection hypInverse = -2 := by
  simp only [scalar, hyp_ricci, Fin.sum_univ_two]
  simp [hypMetric, hypInverse]
  ring

/-- In two dimensions Einstein's tensor is zero, and the example shows it. This checks the
signs and the factor one half in the definitions. -/
theorem hyp_einstein : einstein planeD hypConnection hypMetric hypInverse = 0 := by
  have h2 : (-2 : MvPolynomial (Fin 2) ℝ) = (2 : ℝ) • (-1 : MvPolynomial (Fin 2) ℝ) := by
    rw [two_smul]
    ring
  have h : (1 / 2 : ℝ) • (-2 : MvPolynomial (Fin 2) ℝ) = -1 := by
    rw [h2, smul_smul]
    norm_num
  rw [einstein, hyp_ricci, hyp_scalar, h, neg_one_smul, sub_neg_eq_add, neg_add_cancel]

/-- **The assumptions can all be met, by a metric that is not flat.** Polynomials in two
variables carry a symmetric metric with an inverse and a torsion-free compatible connection,
and its scalar curvature is `-2`. So the theorems of this file are not empty. -/
theorem curved_example_meets_assumptions :
    Commuting planeD ∧ TorsionFree hypConnection ∧ hypMetricᵀ = hypMetric ∧
      hypMetric * hypInverse = 1 ∧ Compatible planeD hypConnection hypMetric ∧
      scalar planeD hypConnection hypInverse = -2 :=
  ⟨planeD_commuting, hypConnection_torsion_free, hypMetric_symm, hypMetric_inverse,
    hypConnection_compatible, hyp_scalar⟩

/-- **The last step of Jacobson's argument has an instance.** In the example the metric is a
conserved tensor, and the Ricci tensor is minus one times it. So the assumptions of
`cosmological_constant_step` can be met by a curved metric. -/
theorem hyp_meets_jacobson_assumptions :
    (∀ d, divergence planeD hypConnection hypInverse hypMetric d = 0) ∧
      ∀ b d, ricci planeD hypConnection b d + 0 * hypMetric b d = (-1) * hypMetric b d := by
  constructor
  · intro d
    simp only [divergence,
      nablaLow_metric planeD hypConnection hypMetric hypConnection_compatible,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
  · intro b d
    rw [hyp_ricci, Matrix.neg_apply]
    ring

/-- The connection written out for the example is the one Christoffel's formula gives. -/
theorem hypConnection_eq_leviCivita (c : Fin 2) :
    hypConnection c = leviCivita planeD hypMetric hypInverse c :=
  leviCivita_unique planeD hypConnection hypMetric hypInverse hypMetric_symm hypMetric_inverse
    hypConnection_torsion_free hypConnection_compatible c

end Examples

/-! ## Smooth functions -/

section Smooth

open scoped ContDiff

/-- The smooth real functions on `ℝⁿ`, as an algebra. -/
def SmoothFn (n : ℕ) : Subalgebra ℝ ((Fin n → ℝ) → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :=
    show ContDiff ℝ ∞ (f * g) from hf.mul hg
  add_mem' {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :=
    show ContDiff ℝ ∞ (f + g) from hf.add hg
  algebraMap_mem' r := show ContDiff ℝ ∞ (fun _ : Fin n → ℝ => r) from contDiff_const

/-- An element of `SmoothFn n` is a smooth function. -/
theorem smooth_contDiff (f : SmoothFn n) : ContDiff ℝ ∞ (f : (Fin n → ℝ) → ℝ) := f.2

/-- A smooth function has a derivative at every point. -/
theorem smooth_differentiable (f : SmoothFn n) : Differentiable ℝ (f : (Fin n → ℝ) → ℝ) :=
  (smooth_contDiff f).differentiable (by simp)

/-- The derivative of a function along the `i`-th coordinate. -/
noncomputable def pd (i : Fin n) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => fderiv ℝ f x (Pi.single i 1)

/-- A partial derivative of a smooth function is smooth. -/
theorem pd_contDiff (i : Fin n) {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pd i f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact h1.clm_apply contDiff_const

/-- The partial derivative along the `i`-th coordinate, as a linear map on smooth functions. -/
noncomputable def smoothDLin (n : ℕ) (i : Fin n) : SmoothFn n →ₗ[ℝ] SmoothFn n where
  toFun f := ⟨pd i f, pd_contDiff i (smooth_contDiff f)⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    simp only [pd, Subalgebra.coe_add]
    rw [fderiv_add (smooth_differentiable f x) (smooth_differentiable g x)]
    simp [pd]
  map_smul' r f := by
    apply Subtype.ext
    funext x
    simp only [pd, Subalgebra.coe_smul, RingHom.id_apply]
    rw [fderiv_const_smul (smooth_differentiable f x)]
    simp [pd]

theorem smoothDLin_apply (i : Fin n) (f : SmoothFn n) (x : Fin n → ℝ) :
    (smoothDLin n i f : (Fin n → ℝ) → ℝ) x
      = fderiv ℝ (f : (Fin n → ℝ) → ℝ) x (Pi.single i 1) := rfl

/-- The partial derivative along the `i`-th coordinate of `ℝⁿ`. It obeys the product rule. -/
noncomputable def smoothD (n : ℕ) (i : Fin n) : Derivation ℝ (SmoothFn n) (SmoothFn n) :=
  Derivation.mk' (smoothDLin n i) (by
    intro f g
    apply Subtype.ext
    funext x
    simp only [Subalgebra.coe_add, smul_eq_mul, Subalgebra.coe_mul, Pi.add_apply, Pi.mul_apply,
      smoothDLin_apply]
    rw [fderiv_mul (smooth_differentiable f x) (smooth_differentiable g x)]
    simp)

/-- The value of a partial derivative at a point is the usual derivative of the function along
that coordinate. -/
theorem smoothD_apply (i : Fin n) (f : SmoothFn n) (x : Fin n → ℝ) :
    (smoothD n i f : (Fin n → ℝ) → ℝ) x
      = fderiv ℝ (f : (Fin n → ℝ) → ℝ) x (Pi.single i 1) := rfl

/-- **Smooth functions are an algebra of the kind this file needs.** Partial derivatives of a
smooth function commute. -/
theorem smoothD_commuting (n : ℕ) : Commuting (smoothD n) := by
  intro i j f
  apply Subtype.ext
  funext x
  show fderiv ℝ (fun y => fderiv ℝ (f : (Fin n → ℝ) → ℝ) y (Pi.single j 1)) x (Pi.single i 1)
     = fderiv ℝ (fun y => fderiv ℝ (f : (Fin n → ℝ) → ℝ) y (Pi.single i 1)) x (Pi.single j 1)
  have hd : DifferentiableAt ℝ (fderiv ℝ (f : (Fin n → ℝ) → ℝ)) x :=
    (((smooth_contDiff f).fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have key : ∀ v w : Fin n → ℝ,
      fderiv ℝ (fun y => fderiv ℝ (f : (Fin n → ℝ) → ℝ) y v) x w
        = fderiv ℝ (fderiv ℝ (f : (Fin n → ℝ) → ℝ)) x w v := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    simp
  rw [key, key]
  exact ((smooth_contDiff f).contDiffAt.isSymmSndFDerivAt h2) _ _

/-- **Einstein's tensor of a smooth metric is conserved.** Take any symmetric matrix of smooth
functions on `ℝⁿ` that has an inverse with smooth entries. Its Einstein tensor, built from the
metric alone, has zero divergence at every point. -/
theorem smooth_einstein_tensor_conserved (g ginv : Matrix (Fin n) (Fin n) (SmoothFn n))
    (hg : gᵀ = g) (hinv : g * ginv = 1) (d : Fin n) :
    divergence (smoothD n) (leviCivita (smoothD n) g ginv) ginv
      (einstein (smoothD n) (leviCivita (smoothD n) g ginv) g ginv) d = 0 :=
  einstein_tensor_of_metric_conserved (smoothD n) g ginv (smoothD_commuting n) hg hinv d

/-- **The contracted Bianchi identity of a smooth metric.** -/
theorem smooth_contracted_bianchi (g ginv : Matrix (Fin n) (Fin n) (SmoothFn n))
    (hg : gᵀ = g) (hinv : g * ginv = 1) (d : Fin n) :
    divergence (smoothD n) (leviCivita (smoothD n) g ginv) ginv
        (ricci (smoothD n) (leviCivita (smoothD n) g ginv)) d
      = (1 / 2 : ℝ) • smoothD n d (scalar (smoothD n) (leviCivita (smoothD n) g ginv) ginv) :=
  contracted_bianchi_of_metric (smoothD n) g ginv (smoothD_commuting n) hg hinv d

/-- A smooth function on `ℝⁿ` whose partial derivatives all vanish is a constant. So for
smooth functions, constant in the sense of this file means constant. -/
theorem smooth_constant (f : SmoothFn n) (hf : ∀ e, smoothD n e f = 0) :
    ∃ c : ℝ, f = algebraMap ℝ (SmoothFn n) c := by
  have h1 : ∀ (i : Fin n) (x : Fin n → ℝ),
      fderiv ℝ (f : (Fin n → ℝ) → ℝ) x (Pi.single i 1) = 0 := by
    intro i x
    have h := congrArg (fun g : SmoothFn n => (g : (Fin n → ℝ) → ℝ) x) (hf i)
    simpa [smoothD_apply] using h
  have h0 : ∀ x, fderiv ℝ (f : (Fin n → ℝ) → ℝ) x = 0 := by
    intro x
    apply ContinuousLinearMap.coe_injective
    refine LinearMap.pi_ext fun i r => ?_
    have h2 : (Pi.single i r : Fin n → ℝ) = r • Pi.single i 1 := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    have h4 : fderiv ℝ (f : (Fin n → ℝ) → ℝ) x (Pi.single i r) = 0 := by
      rw [h2, map_smul, h1 i x, smul_zero]
    exact h4
  refine ⟨(f : (Fin n → ℝ) → ℝ) 0, Subtype.ext (funext fun x => ?_)⟩
  have h3 := is_const_of_fderiv_eq_zero (smooth_differentiable f) h0 x 0
  simpa using h3

/-- **Einstein's equation for smooth fields.** Let the Ricci tensor of a smooth metric plus an
unknown smooth function `f` times the metric equal a number `κ` times a conserved tensor `T`.
Then Einstein's equation holds, and the cosmological constant `Λ` in it is a real number. -/
theorem smooth_einstein_equation (g ginv : Matrix (Fin n) (Fin n) (SmoothFn n))
    (hg : gᵀ = g) (hinv : g * ginv = 1) (f : SmoothFn n) (κ : ℝ)
    (T : Matrix (Fin n) (Fin n) (SmoothFn n))
    (hT : ∀ d, divergence (smoothD n) (leviCivita (smoothD n) g ginv) ginv T d = 0)
    (h : ricci (smoothD n) (leviCivita (smoothD n) g ginv) + f • g = κ • T) :
    ∃ Λ : ℝ, einstein (smoothD n) (leviCivita (smoothD n) g ginv) g ginv + Λ • g = κ • T := by
  have hE := einstein_equation_with_cosmological_constant (smoothD n)
    (leviCivita (smoothD n) g ginv) g ginv (smoothD_commuting n)
    (leviCivita_torsion_free (smoothD n) g ginv hg) hg hinv
    (leviCivita_compatible (smoothD n) g ginv hg hinv) f (algebraMap ℝ (SmoothFn n) κ)
    (fun e => Derivation.map_algebraMap _ κ) T hT
    (fun b d => by
      have h1 := congrFun (congrFun h b) d
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
        Algebra.smul_def] at h1
      exact h1)
  obtain ⟨Λ, hΛ, hE⟩ := hE
  obtain ⟨c, rfl⟩ := smooth_constant Λ hΛ
  refine ⟨c, ?_⟩
  rw [algebraMap_smul, algebraMap_smul] at hE
  exact hE

end Smooth

/-! ## Any small field, to first order

The first-order statement `riemann_to_first_order` works modulo an ideal of small
quantities. Here is a model in which it applies to any small field, not only to one wave.
Elements of `TrivSqZeroExt R R` are `x + ε y` with `x` and `y` in `R` and `ε² = 0`. The
derivatives of `R` act on both parts. The metric is the flat one plus `ε h`, where `h` is any
symmetric matrix of elements of `R`. With `R` the smooth functions on `ℝ⁴`, `h` is any smooth
field.
-/

section SmallField

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- A derivative of `R`, applied to both parts of `x + ε y`. As a linear map. -/
def dualLin (D : Derivation ℝ R R) : TrivSqZeroExt R R →ₗ[ℝ] TrivSqZeroExt R R where
  toFun x := TrivSqZeroExt.inl (D x.fst) + TrivSqZeroExt.inr (D x.snd)
  map_add' x y := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp
  map_smul' r x := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- The same derivative on `x + ε y`, with `ε² = 0`. It obeys the product rule. -/
def dualDer (D : Derivation ℝ R R) : Derivation ℝ (TrivSqZeroExt R R) (TrivSqZeroExt R R) :=
  Derivation.mk' (dualLin D) (by
    intro a b
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [dualLin]
    · simp [dualLin]
      ring)

/-- The derivative acts on the part outside `ε` as on `R`. -/
theorem dualDer_fst (D : Derivation ℝ R R) (x : TrivSqZeroExt R R) :
    (dualDer D x).fst = D x.fst := by
  simp [dualDer, dualLin]

/-- The derivative acts on the part along `ε` as on `R`. -/
theorem dualDer_snd (D : Derivation ℝ R R) (x : TrivSqZeroExt R R) :
    (dualDer D x).snd = D x.snd := by
  simp [dualDer, dualLin]

/-- If the derivatives of `R` commute, so do their extensions. -/
theorem dualDer_commuting {δ : Fin n → Derivation ℝ R R} (hδ : Commuting δ) :
    Commuting fun i => dualDer (δ i) := by
  intro i j f
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [dualDer_fst, hδ i j]
  · simp only [dualDer_snd, hδ i j]

/-- The small quantities: those with no part outside `ε`. -/
def epsPart : Ideal (TrivSqZeroExt R R) := RingHom.ker (TrivSqZeroExt.fstHom ℝ R R).toRingHom

/-- A quantity is small exactly when its part outside `ε` is zero. -/
theorem mem_epsPart (x : TrivSqZeroExt R R) : x ∈ epsPart ↔ x.fst = 0 := by
  rw [epsPart, RingHom.mem_ker]
  rfl

/-- In this model the terms of second order are exactly zero. -/
theorem epsPart_mul_epsPart : (epsPart : Ideal (TrivSqZeroExt R R)) * epsPart = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [mem_epsPart] at hx hy
  rw [Ideal.mem_bot]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [hx, hy]
  · simp [hx, hy]

/-- The metric `η + ε h`, for any matrix `h` of elements of `R`. -/
def smallMetric (h : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) (TrivSqZeroExt R R) :=
  flat + (TrivSqZeroExt.inr 1 : TrivSqZeroExt R R) • h.map TrivSqZeroExt.inl

/-- Its inverse, `η - ε η h η`. -/
def smallInverse (h : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) (TrivSqZeroExt R R) :=
  flat - flat * ((TrivSqZeroExt.inr 1 : TrivSqZeroExt R R) • h.map TrivSqZeroExt.inl) * flat

/-- The entries of the metric `η + ε h`. -/
theorem smallMetric_apply (h : Matrix (Fin 4) (Fin 4) R) (a b : Fin 4) :
    smallMetric h a b
      = TrivSqZeroExt.inl (algebraMap ℝ R (Forces.eta a b)) + TrivSqZeroExt.inr (h a b) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [smallMetric, flat_apply]
    rfl
  · simp [smallMetric, flat_apply]
    rfl

/-- `smallInverse` is the inverse of the metric. -/
theorem smallMetric_inverse (h : Matrix (Fin 4) (Fin 4) R) :
    smallMetric h * smallInverse h = 1 := by
  have he : (TrivSqZeroExt.inr 1 : TrivSqZeroExt R R) * TrivSqZeroExt.inr 1 = 0 :=
    TrivSqZeroExt.inr_mul_inr R 1 1
  exact first_order_inverse flat_mul_flat (smul_mul_smul_zero he _ _)

/-- The metric is symmetric when `h` is. -/
theorem smallMetric_symm (h : Matrix (Fin 4) (Fin 4) R) (hh : hᵀ = h) :
    (smallMetric h)ᵀ = smallMetric h := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.transpose_apply, smallMetric_apply, smallMetric_apply, eta_comm b a]
  congr 2
  exact congrFun (congrFun hh a) b

/-- Every first derivative of the metric is small. -/
theorem smallMetric_deriv_mem (δ : Fin 4 → Derivation ℝ R R) (h : Matrix (Fin 4) (Fin 4) R)
    (c a b : Fin 4) : dualDer (δ c) (smallMetric h a b) ∈ epsPart := by
  rw [mem_epsPart, dualDer_fst, smallMetric_apply]
  simp

/-- Two derivatives of the metric are `ε` times two derivatives of `h`. -/
theorem smallMetric_second_deriv (δ : Fin 4 → Derivation ℝ R R)
    (h : Matrix (Fin 4) (Fin 4) R) (x y a b : Fin 4) :
    dualDer (δ x) (dualDer (δ y) (smallMetric h a b))
      = TrivSqZeroExt.inr (δ x (δ y (h a b))) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [dualDer_fst, dualDer_fst, smallMetric_apply]
    simp
  · rw [dualDer_snd, dualDer_snd, smallMetric_apply]
    simp

/-- **The Riemann tensor of any small field.** For the flat metric plus `ε h`, with `ε² = 0`
and `h` any symmetric matrix, the Riemann tensor with all indices down is exactly `ε` times
half the usual combination of four second derivatives of `h`. This is
`riemann_to_first_order` with its assumptions met, and the terms of second order are zero
in the model. -/
theorem small_field_riemann {δ : Fin 4 → Derivation ℝ R R} (hδ : Commuting δ)
    (h : Matrix (Fin 4) (Fin 4) R) (hh : hᵀ = h) (a b c d : Fin 4) :
    (smallMetric h * curvature (fun i => dualDer (δ i))
        (leviCivita (fun i => dualDer (δ i)) (smallMetric h) (smallInverse h)) c d) a b
      = TrivSqZeroExt.inr ((1 / 2 : ℝ) • (δ b (δ c (h a d)) + δ a (δ d (h b c))
          - δ a (δ c (h b d)) - δ b (δ d (h a c)))) := by
  have hg := smallMetric_symm h hh
  have hinv := smallMetric_inverse h
  have key := riemann_to_first_order (fun i => dualDer (δ i))
    (leviCivita (fun i => dualDer (δ i)) (smallMetric h) (smallInverse h))
    (smallMetric h) (smallInverse h) (dualDer_commuting hδ) hg hinv
    (leviCivita_torsion_free _ _ _ hg) (leviCivita_compatible _ _ _ hg hinv) epsPart
    (smallMetric_deriv_mem δ h) a b c d
  rw [epsPart_mul_epsPart, Ideal.mem_bot, sub_eq_zero] at key
  rw [key]
  simp only [smallMetric_second_deriv]
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp

end SmallField

/-- **Any smooth small field.** The same for a field `h` of smooth functions on `ℝ⁴`. So the
first-order Riemann tensor holds for every smooth small field on the flat background, not
only for one plane wave. -/
theorem smooth_small_field_riemann (h : Matrix (Fin 4) (Fin 4) (SmoothFn 4)) (hh : hᵀ = h)
    (a b c d : Fin 4) :
    (smallMetric h * curvature (fun i => dualDer (smoothD 4 i))
        (leviCivita (fun i => dualDer (smoothD 4 i)) (smallMetric h) (smallInverse h)) c d) a b
      = TrivSqZeroExt.inr ((1 / 2 : ℝ) • (smoothD 4 b (smoothD 4 c (h a d))
          + smoothD 4 a (smoothD 4 d (h b c)) - smoothD 4 a (smoothD 4 c (h b d))
          - smoothD 4 b (smoothD 4 d (h a c)))) :=
  small_field_riemann (smoothD_commuting 4) h hh a b c d

end Theory.Curvature
