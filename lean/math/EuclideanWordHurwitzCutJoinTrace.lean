import math.EuclideanWordHurwitzCutJoinPoly
import math.EuclideanWordHurwitzCutJoinMatrix

/-!
# The cut-and-join identity: traces

Write `P = cycleSum N σ` for a permutation `σ` of the `n` sheets, `ϑ_a = x_a ∂/∂x_a`, and
`T = Sg σ * Dg` for the product of the permutation matrix of `σ` and the diagonal matrix of
monomials (both indexed by colourings, see `EuclideanWordHurwitzCutJoinMatrix`). This file
computes traces:

* `trace_Sg_mul_Dg`: `tr T = P`;
* `trace_Ea_same`: `tr (Ea a a * T) = ϑ_a P`;
* `sum_theta_cycleSum`: `∑_a ϑ_a P = n P` (`P` is homogeneous of degree `n`).

For `uTr σ a b = tr (Ea a b * Ea b a * T)` it proves

* `uTr_same`: `uTr σ a a = ϑ_a ϑ_a P`;
* `uTr_sub`: `uTr σ a b - uTr σ b a = ϑ_a P - ϑ_b P`;
* `X_mul_uTr`: `x_b · uTr σ a b = x_a · uTr σ b a`;
* `sum_uTr`: `∑_{a,b} uTr σ a b = n N P + 2 ∑_τ cycleSum N (τ σ)`, the sum over all
  transpositions `τ`.

The last statement is where the transpositions enter: `∑_{a,b} Ea a b * Ea b a` is the sum over
all ordered pairs of sheets `(k, l)` of "exchange the colours of `k` and `l`", which for `k ≠ l`
is the permutation matrix of the transposition `(k l)` and for `k = l` is `N` times the identity.

The Vandermonde product does not appear in this file. The cut-and-join identity is assembled
from these statements in `EuclideanWordHurwitzCutJoin`.
-/
namespace Theory.EuclideanWord.Hurwitz.CutJoinProof
noncomputable section
set_option autoImplicit false
open Equiv Finset MvPolynomial

/-! ## The trace of `Sg σ * Dg` -/

/-- The contribution of one colouring to `cycleSum`: its monomial if the colouring is constant on
the cycles of `σ`, and zero otherwise. -/
def fixMono {N n : ℕ} (σ : Perm (Fin n)) (f : Col N n) : Poly N :=
  if ∀ k, f (σ k) = f k then mono f else 0

theorem cycleSum_eq_sum_fixMono (N : ℕ) {n : ℕ} (σ : Perm (Fin n)) :
    cycleSum N σ = ∑ f : Col N n, fixMono σ f :=
  rfl

/-- The diagonal entries of `Sg σ * Dg`. -/
theorem Sg_mul_Dg_apply_self {N n : ℕ} (σ : Perm (Fin n)) (f : Col N n) :
    (Sg σ * Dg N n : Matrix (Col N n) (Col N n) (Poly N)) f f = fixMono σ f := by
  rw [Sg, rowOp_mul_apply, ite_eq_left trivial, Dg, Matrix.diagonal_apply, fixMono]
  by_cases h : ∀ k, f (σ k) = f k
  · have h' : f ∘ σ = f := funext h
    rw [ite_eq_left h, ite_eq_left h', h']
  · have h' : ¬(f ∘ σ = f) := fun e => h fun k => congrFun e k
    rw [ite_eq_right h, ite_eq_right h']

/-- The trace of `Sg σ * Dg` is `cycleSum N σ`. -/
theorem trace_Sg_mul_Dg {N n : ℕ} (σ : Perm (Fin n)) :
    Matrix.trace (Sg σ * Dg N n) = cycleSum N σ := by
  rw [cycleSum_eq_sum_fixMono, Matrix.trace]
  exact Finset.sum_congr rfl fun f _ => Sg_mul_Dg_apply_self σ f

/-- The trace of a diagonal matrix times `Sg σ * Dg`. -/
theorem trace_diagonal_mul {N n : ℕ} (c : Col N n → Poly N) (σ : Perm (Fin n)) :
    Matrix.trace (Matrix.diagonal c * (Sg σ * Dg N n)) = ∑ f, c f * fixMono σ f := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Sg_mul_Dg_apply_self]

/-- Moving a scalar out of the second factor under the trace. -/
theorem trace_mul_smul {N n : ℕ} (A B : Matrix (Col N n) (Col N n) (Poly N)) (c : Poly N) :
    Matrix.trace (A * c • B) = c * Matrix.trace (A * B) := by
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-! ## The operators `ϑ_a` on `cycleSum` -/

/-- `ϑ_a` multiplies the monomial of a colouring by its number of sheets of colour `a`. -/
theorem theta_mono {N n : ℕ} (a : Fin N) (f : Col N n) :
    theta a (mono f) = cnt a f * mono f := by
  rw [mono, theta_prod, cnt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [theta_X]
  by_cases h : f k = a
  · have key := Finset.prod_erase_mul univ (fun j => (X (f j) : Poly N)) (Finset.mem_univ k)
    rw [ite_eq_left h, ite_eq_left h, one_mul, ← h]
    exact key
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_mul]

/-- The number of sheets of a colour is a constant polynomial. -/
theorem theta_cnt {N n : ℕ} (a b : Fin N) (f : Col N n) : theta a (cnt b f) = 0 := by
  rw [cnt, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : f k = b
  · rw [ite_eq_left h, theta_one]
  · rw [ite_eq_right h, map_zero]

theorem theta_cnt_mul {N n : ℕ} (a b : Fin N) (f : Col N n) (G : Poly N) :
    theta a (cnt b f * G) = cnt b f * theta a G := by
  rw [theta_mul, theta_cnt, zero_mul, zero_add]

theorem theta_fixMono {N n : ℕ} (a : Fin N) (σ : Perm (Fin n)) (f : Col N n) :
    theta a (fixMono σ f) = cnt a f * fixMono σ f := by
  rw [fixMono]
  by_cases h : ∀ k, f (σ k) = f k
  · rw [ite_eq_left h, theta_mono]
  · rw [ite_eq_right h, map_zero, mul_zero]

/-- `ϑ_a` of `cycleSum`: each colouring is weighted by its number of sheets of colour `a`. -/
theorem theta_cycleSum {N n : ℕ} (a : Fin N) (σ : Perm (Fin n)) :
    theta a (cycleSum N σ) = ∑ f : Col N n, cnt a f * fixMono σ f := by
  rw [cycleSum_eq_sum_fixMono, map_sum]
  exact Finset.sum_congr rfl fun f _ => theta_fixMono a σ f

theorem theta_theta_cycleSum {N n : ℕ} (a : Fin N) (σ : Perm (Fin n)) :
    theta a (theta a (cycleSum N σ)) = ∑ f : Col N n, cnt a f * (cnt a f * fixMono σ f) := by
  rw [theta_cycleSum, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [theta_cnt_mul, theta_fixMono]

/-- Every sheet has exactly one colour. -/
theorem sum_cnt {N n : ℕ} (f : Col N n) : ∑ a : Fin N, cnt a f = (n : Poly N) := by
  have h : ∀ k : Fin n, ∑ a : Fin N, (if f k = a then (1 : Poly N) else 0) = 1 := by
    intro k
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ (f k))]
  calc ∑ a : Fin N, cnt a f
      = ∑ a : Fin N, ∑ k : Fin n, (if f k = a then (1 : Poly N) else 0) := rfl
    _ = ∑ k : Fin n, ∑ a : Fin N, (if f k = a then (1 : Poly N) else 0) := Finset.sum_comm
    _ = ∑ _k : Fin n, (1 : Poly N) := Finset.sum_congr rfl fun k _ => h k
    _ = (n : Poly N) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- `cycleSum N σ` is homogeneous of degree `n`: `∑_a ϑ_a P = n P`. -/
theorem sum_theta_cycleSum {N n : ℕ} (σ : Perm (Fin n)) :
    ∑ a : Fin N, theta a (cycleSum N σ) = (n : Poly N) * cycleSum N σ :=
  calc ∑ a : Fin N, theta a (cycleSum N σ)
      = ∑ a : Fin N, ∑ f : Col N n, cnt a f * fixMono σ f :=
        Finset.sum_congr rfl fun a _ => theta_cycleSum a σ
    _ = ∑ f : Col N n, ∑ a : Fin N, cnt a f * fixMono σ f := Finset.sum_comm
    _ = ∑ f : Col N n, (n : Poly N) * fixMono σ f :=
        Finset.sum_congr rfl fun f _ => by rw [← Finset.sum_mul, sum_cnt]
    _ = (n : Poly N) * cycleSum N σ := by rw [cycleSum_eq_sum_fixMono, Finset.mul_sum]

/-- The trace of `Ea a a * (Sg σ * Dg)` is `ϑ_a` of `cycleSum`. -/
theorem trace_Ea_same {N n : ℕ} (σ : Perm (Fin n)) (a : Fin N) :
    Matrix.trace (Ea a a * (Sg σ * Dg N n)) = theta a (cycleSum N σ) := by
  rw [Ea_same, trace_diagonal_mul, theta_cycleSum]

/-! ## The traces `uTr` -/

/-- `uTr σ a b = tr (Ea a b * Ea b a * (Sg σ * Dg))`. -/
def uTr {N n : ℕ} (σ : Perm (Fin n)) (a b : Fin N) : Poly N :=
  Matrix.trace (Ea a b * Ea b a * (Sg σ * Dg N n))

/-- On the diagonal, `uTr σ a a = ϑ_a ϑ_a P`. -/
theorem uTr_same {N n : ℕ} (σ : Perm (Fin n)) (a : Fin N) :
    uTr σ a a = theta a (theta a (cycleSum N σ)) := by
  rw [uTr, Ea_same, Matrix.diagonal_mul_diagonal, trace_diagonal_mul, theta_theta_cycleSum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mul_assoc]

/-- The difference of the two mirror traces: `uTr σ a b - uTr σ b a = ϑ_a P - ϑ_b P`. -/
theorem uTr_sub {N n : ℕ} (σ : Perm (Fin n)) (a b : Fin N) :
    uTr σ a b - uTr σ b a = theta a (cycleSum N σ) - theta b (cycleSum N σ) := by
  rw [uTr, uTr, ← Matrix.trace_sub, ← sub_mul, Ea_comm, sub_mul, Matrix.trace_sub,
    trace_Ea_same, trace_Ea_same]

/-- The two mirror traces are proportional: `x_b · uTr σ a b = x_a · uTr σ b a`. -/
theorem X_mul_uTr {N n : ℕ} (σ : Perm (Fin n)) (a b : Fin N) :
    X b * uTr σ a b = X a * uTr σ b a := by
  have h1 : uTr σ a b = Matrix.trace (Sg σ * Ea b a * (Dg N n * Ea a b)) :=
    calc uTr σ a b
        = Matrix.trace (Ea a b * (Ea b a * (Sg σ * Dg N n))) := by rw [uTr, mul_assoc]
      _ = Matrix.trace (Ea b a * (Sg σ * Dg N n) * Ea a b) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Sg σ * Ea b a * (Dg N n * Ea a b)) := by
          rw [Sg_mul_Ea]
          simp only [mul_assoc]
  have h2 : (Sg σ * Ea b a * (Ea a b * Dg N n) : Matrix (Col N n) (Col N n) (Poly N)) =
      Ea b a * Ea a b * (Sg σ * Dg N n) :=
    calc (Sg σ * Ea b a * (Ea a b * Dg N n) : Matrix (Col N n) (Col N n) (Poly N))
        = Ea b a * (Sg σ * Ea a b) * Dg N n := by
          rw [Sg_mul_Ea]
          simp only [mul_assoc]
      _ = Ea b a * Ea a b * (Sg σ * Dg N n) := by
          rw [Sg_mul_Ea]
          simp only [mul_assoc]
  have h3 : X b * Matrix.trace (Sg σ * Ea b a * (Dg N n * Ea a b)) =
      X a * Matrix.trace (Sg σ * Ea b a * (Ea a b * Dg N n)) := by
    rw [← trace_mul_smul, ← trace_mul_smul, Dg_mul_Ea]
  rw [h1, h3, h2, uTr]

/-! ## The sum of all `uTr` -/

/-- The trace for one ordered pair of sheets: exchange the colours of `k` and `l`, then apply
`Sg σ * Dg`. -/
def pairTr {N n : ℕ} (σ : Perm (Fin n)) (k l : Fin n) : Poly N :=
  Matrix.trace ((∑ a : Fin N, ∑ b : Fin N, Ek k a b * Ek l b a) * (Sg σ * Dg N n))

theorem uTr_eq_sum {N n : ℕ} (σ : Perm (Fin n)) (a b : Fin N) :
    uTr σ a b = ∑ k, ∑ l, Matrix.trace (Ek k a b * Ek l b a * (Sg σ * Dg N n)) := by
  rw [uTr, Ea, Ea, Finset.sum_mul_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Matrix.trace_sum]

theorem pairTr_eq_sum {N n : ℕ} (σ : Perm (Fin n)) (k l : Fin n) :
    pairTr σ k l =
      ∑ a : Fin N, ∑ b : Fin N, Matrix.trace (Ek k a b * Ek l b a * (Sg σ * Dg N n)) := by
  rw [pairTr, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Matrix.trace_sum]

/-- For a sheet paired with itself the exchange is `N` times the identity. -/
theorem pairTr_self {N n : ℕ} (σ : Perm (Fin n)) (k : Fin n) :
    pairTr σ k k = (N : Poly N) * cycleSum N σ := by
  have h : ∑ a : Fin N, ∑ b : Fin N,
      (Ek k a b * Ek k b a : Matrix (Col N n) (Col N n) (Poly N)) =
        ∑ _b : Fin N, (1 : Matrix (Col N n) (Col N n) (Poly N)) :=
    calc ∑ a : Fin N, ∑ b : Fin N,
          (Ek k a b * Ek k b a : Matrix (Col N n) (Col N n) (Poly N))
        = ∑ a : Fin N, ∑ _b : Fin N, (Ek k a a : Matrix (Col N n) (Col N n) (Poly N)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Ek_mul_same k a b a
      _ = ∑ _b : Fin N, ∑ a : Fin N, (Ek k a a : Matrix (Col N n) (Col N n) (Poly N)) :=
          Finset.sum_comm
      _ = ∑ _b : Fin N, (1 : Matrix (Col N n) (Col N n) (Poly N)) :=
          Finset.sum_congr rfl fun _ _ => sum_Ek_same k
  rw [pairTr, h, Finset.sum_mul, Matrix.trace_sum, one_mul, trace_Sg_mul_Dg, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- For two different sheets the exchange is the transposition. -/
theorem pairTr_of_ne {N n : ℕ} (σ : Perm (Fin n)) {k l : Fin n} (hkl : k ≠ l) :
    (pairTr σ k l : Poly N) = cycleSum N (Equiv.swap k l * σ) := by
  rw [pairTr, sum_Ek_mul_Ek hkl, ← mul_assoc, Sg_mul, trace_Sg_mul_Dg]

/-- The sum of all `uTr σ a b`: the pairs of equal sheets give `n N P`, and each transposition is
counted twice. -/
theorem sum_uTr {N n : ℕ} (σ : Perm (Fin n)) :
    ∑ a : Fin N, ∑ b : Fin N, uTr σ a b =
      (n : Poly N) * ((N : Poly N) * cycleSum N σ) +
        2 * ∑ τ ∈ swaps n, cycleSum N (τ * σ) := by
  have h1 : ∑ a : Fin N, ∑ b : Fin N, uTr σ a b =
      ∑ k : Fin n, ∑ l : Fin n, (pairTr σ k l : Poly N) :=
    calc ∑ a : Fin N, ∑ b : Fin N, uTr σ a b
        = ∑ a : Fin N, ∑ b : Fin N, ∑ k : Fin n, ∑ l : Fin n,
            Matrix.trace (Ek k a b * Ek l b a * (Sg σ * Dg N n)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => uTr_eq_sum σ a b
      _ = ∑ k : Fin n, ∑ l : Fin n, ∑ a : Fin N, ∑ b : Fin N,
            Matrix.trace (Ek k a b * Ek l b a * (Sg σ * Dg N n)) :=
          sum_comm4 fun (a b : Fin N) (k l : Fin n) =>
            Matrix.trace (Ek k a b * Ek l b a * (Sg σ * Dg N n))
      _ = ∑ k : Fin n, ∑ l : Fin n, (pairTr σ k l : Poly N) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
            (pairTr_eq_sum σ k l).symm
  have h2 : ∑ k : Fin n, ∑ l : Fin n, (pairTr σ k l : Poly N) =
      ∑ k : Fin n, (pairTr σ k k : Poly N) +
        ∑ k : Fin n, ∑ l ∈ Ioi k, ((pairTr σ k l : Poly N) + pairTr σ l k) :=
    sum_sum_triangle fun k l => (pairTr σ k l : Poly N)
  have h3 : ∑ k : Fin n, (pairTr σ k k : Poly N) =
      (n : Poly N) * ((N : Poly N) * cycleSum N σ) := by
    have h : ∑ k : Fin n, (pairTr σ k k : Poly N) =
        ∑ _k : Fin n, (N : Poly N) * cycleSum N σ :=
      Finset.sum_congr rfl fun k _ => pairTr_self σ k
    rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : ∑ k : Fin n, ∑ l ∈ Ioi k, ((pairTr σ k l : Poly N) + pairTr σ l k) =
      2 * ∑ τ ∈ swaps n, cycleSum N (τ * σ) := by
    have h : ∀ k : Fin n, ∀ l ∈ Ioi k, (pairTr σ k l : Poly N) + pairTr σ l k =
        2 * cycleSum N (Equiv.swap k l * σ) := by
      intro k l hl
      have hkl : k ≠ l := ne_of_lt (Finset.mem_Ioi.mp hl)
      rw [pairTr_of_ne σ hkl, pairTr_of_ne σ hkl.symm, Equiv.swap_comm l k, two_mul]
    calc ∑ k : Fin n, ∑ l ∈ Ioi k, ((pairTr σ k l : Poly N) + pairTr σ l k)
        = ∑ k : Fin n, ∑ l ∈ Ioi k, 2 * cycleSum N (Equiv.swap k l * σ) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l hl => h k l hl
      _ = ∑ τ ∈ swaps n, 2 * cycleSum N (τ * σ) :=
          sum_Ioi_swap fun τ : Perm (Fin n) => 2 * cycleSum N (τ * σ)
      _ = 2 * ∑ τ ∈ swaps n, cycleSum N (τ * σ) := (Finset.mul_sum _ _ _).symm
  rw [h1, h2, h3, h4]

end
end Theory.EuclideanWord.Hurwitz.CutJoinProof
