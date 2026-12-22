import math.EuclideanWordHurwitz

/-!
# Branched covers of the torus: class functions and the count

Shared definitions for counting the covers of the torus by `n` sheets with `k` simple branch
points. `coverCount n k` is the number of tuples `(a, b, τ₁, …, τₖ)` of two permutations of the
sheets and `k` transpositions with `a b a⁻¹ b⁻¹ τ₁ ⋯ τₖ = 1`. `swapOpClass n` is the operator
"sum over the products with all transpositions" on the functions of a permutation that are
constant on conjugacy classes. The count is `n!` times the trace of the `k`-th power of that
operator, and the trace is a sum over Young diagrams; both statements are proved in other files.

This file proves only that the operator keeps the class functions. `Independent` is a statement,
proved elsewhere.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Equiv Finset

theorem mem_swaps {n : ℕ} {τ : Perm (Fin n)} : τ ∈ swaps n ↔ τ.IsSwap := by
  classical
  rw [swaps, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- A conjugate of a transposition is a transposition. -/
theorem conj_mem_swaps {n : ℕ} (π : Perm (Fin n)) {τ : Perm (Fin n)} (h : τ ∈ swaps n) :
    π * τ * π⁻¹ ∈ swaps n := by
  rw [mem_swaps, Equiv.Perm.isSwap_iff_cycleType, Equiv.Perm.cycleType_conj]
  exact Equiv.Perm.isSwap_iff_cycleType.mp (mem_swaps.mp h)

/-- The functions of a permutation of `n` sheets that are constant on conjugacy classes. -/
def classSpace (n : ℕ) : Submodule ℚ (Perm (Fin n) → ℚ) where
  carrier := {φ | ∀ σ π : Perm (Fin n), φ (π * σ * π⁻¹) = φ σ}
  add_mem' := fun {a b} ha hb σ π => by
    show a (π * σ * π⁻¹) + b (π * σ * π⁻¹) = a σ + b σ
    rw [ha σ π, hb σ π]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c {x} h σ π => by
    show c • x (π * σ * π⁻¹) = c • x σ
    rw [h σ π]

theorem mem_classSpace {n : ℕ} {φ : Perm (Fin n) → ℚ} :
    φ ∈ classSpace n ↔ ∀ σ π : Perm (Fin n), φ (π * σ * π⁻¹) = φ σ :=
  Iff.rfl

/-- The sum of a function over the products of its argument with all transpositions. -/
def swapOp (n : ℕ) : (Perm (Fin n) → ℚ) →ₗ[ℚ] (Perm (Fin n) → ℚ) where
  toFun φ σ := ∑ τ ∈ swaps n, φ (τ * σ)
  map_add' φ ψ := by
    funext σ
    exact Finset.sum_add_distrib
  map_smul' c φ := by
    funext σ
    show ∑ τ ∈ swaps n, c * φ (τ * σ) = c * ∑ τ ∈ swaps n, φ (τ * σ)
    rw [Finset.mul_sum]

theorem swapOp_apply {n : ℕ} (φ : Perm (Fin n) → ℚ) (σ : Perm (Fin n)) :
    swapOp n φ σ = ∑ τ ∈ swaps n, φ (τ * σ) :=
  rfl

/-- The sum over transpositions keeps the functions that are constant on conjugacy classes. -/
theorem swapOp_mem {n : ℕ} {φ : Perm (Fin n) → ℚ} (h : φ ∈ classSpace n) :
    swapOp n φ ∈ classSpace n := by
  intro σ π
  rw [swapOp_apply, swapOp_apply]
  refine Finset.sum_nbij' (fun τ => π⁻¹ * τ * π) (fun τ => π * τ * π⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    have h1 := conj_mem_swaps π⁻¹ hτ
    rwa [inv_inv] at h1
  · intro τ hτ
    exact conj_mem_swaps π hτ
  · intro τ _
    group
  · intro τ _
    group
  · intro τ _
    have e : τ * (π * σ * π⁻¹) = π * (π⁻¹ * τ * π * σ) * π⁻¹ := by group
    rw [e]
    exact h _ π

/-- The sum over transpositions as an operator on the functions that are constant on conjugacy
classes. -/
def swapOpClass (n : ℕ) : classSpace n →ₗ[ℚ] classSpace n :=
  (swapOp n).restrict fun _ h => swapOp_mem h

theorem swapOpClass_apply {n : ℕ} (φ : classSpace n) (σ : Perm (Fin n)) :
    (swapOpClass n φ : Perm (Fin n) → ℚ) σ = ∑ τ ∈ swaps n, (φ : Perm (Fin n) → ℚ) (τ * σ) :=
  rfl

/-- The number of tuples `(a, b, τ₁, …, τₖ)` of two permutations `a`, `b` of `n` sheets and `k`
transpositions with `a b a⁻¹ b⁻¹ τ₁ ⋯ τₖ = 1`. On paper these tuples are the covers of the torus
by `n` labelled sheets with `k` labelled simple branch points, connected or not. That
identification is not formalized: the definition counts tuples of permutations. -/
def coverCount (n k : ℕ) : ℕ :=
  ((univ ×ˢ univ ×ˢ Fintype.piFinset fun _ : Fin k => swaps n).filter
    fun p : Perm (Fin n) × Perm (Fin n) × (Fin k → Perm (Fin n)) =>
      p.1 * p.2.1 * p.1⁻¹ * p.2.1⁻¹ * (List.ofFn p.2.2).prod = 1).card

/-- The polynomials `cycleSum n σ` in `n` variables are linearly independent over the functions
that are constant on conjugacy classes: a class function `φ` with `∑_σ φ(σ) cycleSum(σ) = 0`
vanishes. For a permutation of cycle type `μ` the polynomial is the product of power sums `p_μ`,
so this says that the `p_μ`, `μ` a partition of `n`, are linearly independent in `n` variables. -/
def Independent (n : ℕ) : Prop :=
  ∀ φ ∈ classSpace n, (∑ σ : Perm (Fin n), φ σ • cycleSum n σ) = 0 → φ = 0

end
end Theory.EuclideanWord.Hurwitz
