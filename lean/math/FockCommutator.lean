import math.OscillatorDegree

/-!
# Adjoint polynomials from iterated Laplacian commutators

The kth commutator of the Laplacian with multiplication by a homogeneous
polynomial of degree k is its constant-coefficient differential operator
times 2^k k!. Conjugating the coefficients and reversing the index
pairing turns this into the Fock adjoint. All identities hold on the
common polynomial domain.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial QuantumField CompletedFock
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type} [Fintype ι]

def iter (e : ι → ι) : ℕ → Poly ι → Module.End ℂ (Poly ι)
  | 0, f => LinearMap.mulLeft ℂ f
  | k+1, f => lap e * iter e k f - iter e k f * lap e

variable (e : ι → ι)

theorem iter_zero (f g : Poly ι) : iter e 0 f g = f * g := rfl

theorem iter_succ (k : ℕ) (f g : Poly ι) :
    iter e (k+1) f g = lap e (iter e k f g) - iter e k f (lap e g) := rfl

theorem iter_add (k : ℕ) (f g v : Poly ι) :
    iter e k (f+g) v = iter e k f v + iter e k g v := by
  induction k generalizing v with
  | zero => rw [iter_zero, iter_zero, iter_zero, add_mul]
  | succ k ih => simp only [iter_succ, ih, map_add]; abel

theorem iter_vanish (k : ℕ) (v : Poly ι) : iter e k 0 v = 0 := by
  induction k generalizing v with
  | zero => rw [iter_zero, zero_mul]
  | succ k ih => rw [iter_succ, ih, ih, map_zero, sub_zero]

variable {e} (he : Function.Involutive e)
include he in
theorem iter_X (k : ℕ) (f : Poly ι) (i : ι) (v : Poly ι) :
    iter e (k+1) (f * X i) v =
      iter e (k+1) f (X i * v) + (2 * ((k:ℂ)+1)) • iter e k f (pderiv (e i) v) := by
  have d (w : Poly ι) : lap e (X i * w) =
      (2:ℂ) • pderiv (e i) w + X i * lap e w := by
    rw [lap_X e he, MvPolynomial.smul_eq_C_mul, map_ofNat]
  induction k generalizing v with
  | zero =>
    simp only [iter_succ, iter_zero, mul_assoc, d, mul_add, mul_smul_comm, Nat.cast_zero,
      zero_add, mul_one]
    abel
  | succ k ih =>
    rw [iter_succ e (k+1), ih, ih, iter_succ e (k+1), d]
    simp only [map_add, map_smul, iter_succ e k, lap_d, Nat.cast_succ]
    module

def scale (k : ℕ) : ℂ := 2^k * k.factorial

theorem scale_ne (k : ℕ) : scale k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

theorem scale_step (k : ℕ) : scale (k+1) = 2 * ((k:ℂ) + 1) * scale k := by
  simp only [scale, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  ring

def Leading (e : ι → ι) (k : ℕ) (f : Poly ι) : Prop :=
  (∀ v, iter e (k+1) (dagger e f) v = 0) ∧
  ∀ u v, ⟪embed u, embed (iter e k (dagger e f) v)⟫_ℂ =
    scale k * ⟪embed (f * u), embed v⟫_ℂ

theorem Leading.zero (e : ι → ι) (k : ℕ) : Leading e k 0 := by
  simp [Leading, iter_vanish]

theorem Leading.const (e : ι → ι) (c : ℂ) : Leading e 0 (C c) := by
  constructor
  · intro v
    rw [dagger_C, iter_succ, iter_zero, iter_zero, ← MvPolynomial.smul_eq_C_mul,
      ← MvPolynomial.smul_eq_C_mul, map_smul, sub_self]
  · intro u v
    simp [iter_zero, dagger_C, ← MvPolynomial.smul_eq_C_mul, scale]
    rw [inner_smul_right, inner_smul_left]

theorem Leading.add {k : ℕ} {f g : Poly ι} (hf : Leading e k f) (hg : Leading e k g) :
    Leading e k (f+g) := by
  constructor
  · intro v
    rw [map_add, iter_add, hf.1, hg.1, add_zero]
  · intro u v
    rw [map_add, iter_add, map_add, inner_add_right, hf.2, hg.2, add_mul, map_add,
      inner_add_left, mul_add]

include he in
theorem Leading.step {k : ℕ} {f : Poly ι} (i : ι) (hf : Leading e k f) :
    Leading e (k+1) (f * X i) := by
  constructor
  · intro v
    rw [map_mul, dagger_X, iter_X he, iter_succ e (k+1), hf.1, hf.1, hf.1, map_zero,
      sub_zero, smul_zero, add_zero]
  · intro u v
    rw [map_mul, dagger_X, iter_X he, hf.1, he i, zero_add, map_smul, inner_smul_right, hf.2,
      scale_step, mul_assoc (2 * _) (scale k), mul_comm f (X i), mul_assoc (X i)]
    exact congrArg (fun z => 2 * ((k:ℂ)+1) * (scale k * z)) (ladder_adjoint i (f*u) v).symm

include he in
theorem leading {k : ℕ} {f : Poly ι} (hf : f.IsHomogeneous k) :
    Leading e k f :=
  by_degree (P := Leading e) (Leading.zero e) (Leading.const e)
    (fun _ _ _ => Leading.add) (fun _ _ i => Leading.step he i) hf

end
end Theory.MatrixOscillator
