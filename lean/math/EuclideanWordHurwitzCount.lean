import math.EuclideanWordHurwitzClass

/-!
# Branched covers of the torus: the count is `n!` times a trace

`coverCount n k` is the number of tuples `(a, b, τ₁, …, τₖ)` of two permutations of `n` sheets and
`k` transpositions with `a b a⁻¹ b⁻¹ τ₁ ⋯ τₖ = 1`. This file proves, for all `n` and `k`,

  `coverCount n k = n! · trace (swapOpClass n ^ k)`      (`coverCount_eq_trace`),

where `swapOpClass n` is the operator "sum over the products with all transpositions" on the
functions of a permutation that are constant on conjugacy classes.

The proof is a class-sum argument. It uses nothing about the symmetric group beyond its order and
the fact that the set of transpositions is closed under conjugation.

* `swapOp_pow_apply`: the `k`-th power of the operator sums a function over the products of the
  `k`-tuples of transpositions, `(swapOp^k φ)(σ) = ∑_t φ(t₀ t₁ ⋯ t_{k-1} σ)`.
* `conjAvg n` averages a function over the conjugates of its argument. It sends every function
  to a class function (`conjAvg_mem`) and fixes the class functions (`conjAvg_of_mem`). So
  `swapOp^k ∘ conjAvg` maps all functions into the class functions and agrees with `swapOp^k`
  there, and its trace on all functions equals the trace of `swapOpClass^k`
  (`trace_swapOpClass_pow_eq_trace_avg`, by Mathlib's
  `LinearMap.trace_restrict_eq_of_forall_mem`).
* In the basis of point masses the trace on all functions is a count: `n!` times it is the number
  of triples `(g, x, t)` with `x (t₀ ⋯ t_{k-1} g) x⁻¹ = g` (`factorial_mul_trace_avg`). Replacing
  `x` by `x⁻¹` turns the condition into `g x g⁻¹ x⁻¹ t₀ ⋯ t_{k-1} = 1`.

For `k = 0` the count is `n!` times the dimension of the space of class functions
(`coverCount_zero_eq`). The tuples counted are then the commuting pairs of permutations; that
identification, and the value `p(n) · n!`, are in `EuclideanWordHurwitzCountPairs`.

Counting the solutions of an equation in a finite group by a trace on its class functions goes
back to Frobenius; Hurwitz used it for branched covers and Dijkgraaf for covers of the torus.

Not proved here: the value of the trace. That it is the sum of `c(λ)^k` over the Young diagrams
`λ` with `n` boxes, `c` the content, is the subject of the other files of this group and rests
on the statements `CutJoin` and `Independent`.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Equiv Finset

/-! ## Sums over tuples -/

/-- A sum over the tuples of length zero has one term. -/
private theorem sum_piFinset_zero {α M : Type*} [AddCommMonoid M] (S : Finset α)
    (f : (Fin 0 → α) → M) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin 0 => S), f t = f Fin.elim0 := by
  rw [Fintype.piFinset_of_isEmpty, Finset.univ_unique, Finset.sum_singleton]
  exact congrArg f (Subsingleton.elim _ _)

/-- A sum over the tuples of length `k + 1` with entries in `S` splits off the first entry. -/
private theorem sum_piFinset_cons {α M : Type*} [AddCommMonoid M] (S : Finset α) (k : ℕ)
    (f : (Fin (k + 1) → α) → M) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin (k + 1) => S), f t =
      ∑ s ∈ Fintype.piFinset (fun _ : Fin k => S), ∑ a ∈ S, f (Fin.cons a s) := by
  refine Eq.trans ?_ (Finset.sum_product_right' S (Fintype.piFinset fun _ : Fin k => S)
    fun a s => f (Fin.cons a s))
  refine Finset.sum_nbij' (fun t => (t 0, Fin.tail t)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have h := Fin.mem_piFinset_iff_zero_tail.mp ht
    exact Finset.mem_product.mpr ⟨h.1, h.2⟩
  · intro p hp
    have hp' := Finset.mem_product.mp hp
    have h0 : (Fin.cons p.1 p.2 : Fin (k + 1) → α) 0 ∈ S := by
      rw [Fin.cons_zero]
      exact hp'.1
    have h1 : Fin.tail (Fin.cons p.1 p.2 : Fin (k + 1) → α) ∈
        Fintype.piFinset (fun _ : Fin k => S) := by
      rw [Fin.tail_cons]
      exact hp'.2
    exact Fin.mem_piFinset_iff_zero_tail.mpr ⟨h0, h1⟩
  · intro t _
    exact Fin.cons_self_tail t
  · intro p _
    have h0 : (Fin.cons p.1 p.2 : Fin (k + 1) → α) 0 = p.1 := by rw [Fin.cons_zero]
    have h1 : Fin.tail (Fin.cons p.1 p.2 : Fin (k + 1) → α) = p.2 := by rw [Fin.tail_cons]
    exact Prod.ext h0 h1
  · intro t _
    exact congrArg f (Fin.cons_self_tail t).symm

/-! ## Powers of the sum over transpositions -/

/-- The `k`-th power of the sum over transpositions is the sum over the `k`-tuples `t` of
transpositions of the function at `t₀ t₁ ⋯ t_{k-1} σ`. -/
theorem swapOp_pow_apply {n : ℕ} (k : ℕ) (φ : Perm (Fin n) → ℚ) (σ : Perm (Fin n)) :
    ((swapOp n ^ k) φ) σ =
      ∑ t ∈ Fintype.piFinset fun _ : Fin k => swaps n, φ ((List.ofFn t).prod * σ) := by
  induction k generalizing φ with
  | zero =>
    rw [pow_zero, one_apply_eq_self, sum_piFinset_zero, List.ofFn_zero, List.prod_nil, one_mul]
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, sum_piFinset_cons]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [swapOp_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [List.ofFn_cons, List.prod_cons, mul_assoc]

/-- The powers of the sum over transpositions keep the class functions. -/
theorem swapOp_pow_mem {n : ℕ} (k : ℕ) {φ : Perm (Fin n) → ℚ} (h : φ ∈ classSpace n) :
    (swapOp n ^ k) φ ∈ classSpace n :=
  Module.End.pow_apply_mem_of_forall_mem k (fun _ hx => swapOp_mem hx) φ h

/-- A power of the operator on class functions is the same power of the operator on all
functions, applied to the class function. -/
theorem swapOpClass_pow_coe {n : ℕ} (k : ℕ) (φ : classSpace n) :
    ((swapOpClass n ^ k) φ : Perm (Fin n) → ℚ) = (swapOp n ^ k) (φ : Perm (Fin n) → ℚ) := by
  rw [swapOpClass, Module.End.pow_restrict k, LinearMap.coe_restrict_apply]

/-- The `k`-th power of the operator on class functions, written out as a sum over the
`k`-tuples of transpositions. -/
theorem swapOpClass_pow_apply {n : ℕ} (k : ℕ) (φ : classSpace n) (σ : Perm (Fin n)) :
    ((swapOpClass n ^ k) φ : Perm (Fin n) → ℚ) σ =
      ∑ t ∈ Fintype.piFinset fun _ : Fin k => swaps n,
        (φ : Perm (Fin n) → ℚ) ((List.ofFn t).prod * σ) := by
  rw [swapOpClass_pow_coe, swapOp_pow_apply]

/-! ## Averaging over conjugates -/

/-- The average of a function of a permutation over the conjugates of its argument:
`(conjAvg φ)(σ) = (1/n!) ∑_π φ(π σ π⁻¹)`. -/
def conjAvg (n : ℕ) : (Perm (Fin n) → ℚ) →ₗ[ℚ] (Perm (Fin n) → ℚ) where
  toFun φ σ := (n.factorial : ℚ)⁻¹ * ∑ π : Perm (Fin n), φ (π * σ * π⁻¹)
  map_add' φ ψ := by
    funext σ
    show (n.factorial : ℚ)⁻¹ * ∑ π : Perm (Fin n), (φ (π * σ * π⁻¹) + ψ (π * σ * π⁻¹)) =
      (n.factorial : ℚ)⁻¹ * ∑ π : Perm (Fin n), φ (π * σ * π⁻¹) +
        (n.factorial : ℚ)⁻¹ * ∑ π : Perm (Fin n), ψ (π * σ * π⁻¹)
    rw [Finset.sum_add_distrib, mul_add]
  map_smul' c φ := by
    funext σ
    show (n.factorial : ℚ)⁻¹ * ∑ π : Perm (Fin n), c * φ (π * σ * π⁻¹) =
      c * ((n.factorial : ℚ)⁻¹ * ∑ π : Perm (Fin n), φ (π * σ * π⁻¹))
    rw [← Finset.mul_sum]
    ring

theorem conjAvg_apply {n : ℕ} (φ : Perm (Fin n) → ℚ) (σ : Perm (Fin n)) :
    conjAvg n φ σ = (n.factorial : ℚ)⁻¹ * ∑ π : Perm (Fin n), φ (π * σ * π⁻¹) :=
  rfl

/-- The average over conjugates is constant on conjugacy classes. -/
theorem conjAvg_mem {n : ℕ} (φ : Perm (Fin n) → ℚ) : conjAvg n φ ∈ classSpace n := by
  refine mem_classSpace.mpr fun σ π => ?_
  have key : ∀ ρ : Perm (Fin n),
      φ (ρ * (π * σ * π⁻¹) * ρ⁻¹) = φ (ρ * π * σ * (ρ * π)⁻¹) :=
    fun ρ => congrArg φ (by group)
  have hsum : ∑ ρ : Perm (Fin n), φ (ρ * (π * σ * π⁻¹) * ρ⁻¹) =
      ∑ ρ : Perm (Fin n), φ (ρ * σ * ρ⁻¹) :=
    Fintype.sum_bijective (fun ρ => ρ * π) (Group.mulRight_bijective π)
      (fun ρ => φ (ρ * (π * σ * π⁻¹) * ρ⁻¹)) (fun ρ => φ (ρ * σ * ρ⁻¹)) key
  rw [conjAvg_apply, conjAvg_apply, hsum]

/-- The average over conjugates fixes the functions that are constant on conjugacy classes. -/
theorem conjAvg_of_mem {n : ℕ} {φ : Perm (Fin n) → ℚ} (h : φ ∈ classSpace n) :
    conjAvg n φ = φ := by
  funext σ
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hs : ∑ π : Perm (Fin n), φ (π * σ * π⁻¹) = (n.factorial : ℚ) * φ σ := by
    rw [Finset.sum_congr rfl fun π _ => mem_classSpace.mp h σ π, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [conjAvg_apply, hs, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-! ## The trace on class functions as a trace on all functions -/

/-- On the class functions, the `k`-th power of the sum over transpositions has the same trace
as the map "average over conjugates, then apply the `k`-th power" on all functions. -/
theorem trace_swapOpClass_pow_eq_trace_avg (n k : ℕ) :
    LinearMap.trace ℚ (classSpace n) (swapOpClass n ^ k) =
      LinearMap.trace ℚ (Perm (Fin n) → ℚ) ((swapOp n ^ k) ∘ₗ conjAvg n) := by
  have hF : ∀ φ, ((swapOp n ^ k) ∘ₗ conjAvg n) φ ∈ classSpace n := fun φ =>
    swapOp_pow_mem k (conjAvg_mem φ)
  have hres : ((swapOp n ^ k) ∘ₗ conjAvg n).restrict (p := classSpace n) (fun φ _ => hF φ) =
      swapOpClass n ^ k := by
    refine LinearMap.ext fun φ => Subtype.ext ?_
    rw [swapOpClass_pow_coe, LinearMap.coe_restrict_apply, LinearMap.comp_apply,
      conjAvg_of_mem φ.2]
  rw [← hres]
  exact LinearMap.trace_restrict_eq_of_forall_mem (classSpace n) _ hF

/-- The trace of a linear map on the functions on a finite type is the sum of its diagonal
entries in the basis of point masses. -/
private theorem trace_pi_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℚ) →ₗ[ℚ] (ι → ℚ)) :
    LinearMap.trace ℚ (ι → ℚ) F = ∑ i, F (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ ι) F, LinearMap.toMatrix_eq_toMatrix']
  rfl

/-- `n!` times the trace of "average over conjugates, then the `k`-th power of the sum over
transpositions" is the number of triples `(g, x, t)` of two permutations and a `k`-tuple of
transpositions with `x (t₀ ⋯ t_{k-1} g) x⁻¹ = g`, written as a sum of indicators. -/
theorem factorial_mul_trace_avg (n k : ℕ) :
    (n.factorial : ℚ) * LinearMap.trace ℚ (Perm (Fin n) → ℚ) ((swapOp n ^ k) ∘ₗ conjAvg n) =
      ∑ g : Perm (Fin n), ∑ x : Perm (Fin n),
        ∑ t ∈ Fintype.piFinset fun _ : Fin k => swaps n,
          if x * ((List.ofFn t).prod * g) * x⁻¹ = g then (1 : ℚ) else 0 := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [trace_pi_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm, LinearMap.comp_apply, swapOp_pow_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [conjAvg_apply, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x * ((List.ofFn t).prod * g) * x⁻¹ = g
  · rw [ite_eq_left h, h, Pi.single_eq_same]
  · rw [ite_eq_right h, Pi.single_eq_of_ne h]

/-! ## The count -/

/-- The number of covers as a sum of indicators over two permutations and a tuple of
transpositions. -/
theorem coverCount_eq_sum (n k : ℕ) :
    (coverCount n k : ℚ) = ∑ a : Perm (Fin n), ∑ b : Perm (Fin n),
      ∑ t ∈ Fintype.piFinset fun _ : Fin k => swaps n,
        if a * b * a⁻¹ * b⁻¹ * (List.ofFn t).prod = 1 then (1 : ℚ) else 0 := by
  unfold coverCount
  rw [Finset.natCast_card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (Finset.sum_product _ _ _).trans ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  exact if_congr Iff.rfl rfl rfl

/-- In a group, `a b a⁻¹ b⁻¹ w = 1` says that conjugation by `b⁻¹` takes `w a` to `a`. -/
private theorem cover_iff {G : Type*} [Group G] (a b w : G) :
    a * b * a⁻¹ * b⁻¹ * w = 1 ↔ b⁻¹ * (w * a) * b⁻¹⁻¹ = a := by
  constructor
  · intro h
    have hw : w = b * a * b⁻¹ * a⁻¹ := by
      calc w = (a * b * a⁻¹ * b⁻¹)⁻¹ * (a * b * a⁻¹ * b⁻¹ * w) := by group
        _ = b * a * b⁻¹ * a⁻¹ := by
          rw [h]
          group
    rw [hw]
    group
  · intro h
    have hw : w = b * a * b⁻¹ * a⁻¹ := by
      calc w = b * (b⁻¹ * (w * a) * b⁻¹⁻¹) * b⁻¹ * a⁻¹ := by group
        _ = b * a * b⁻¹ * a⁻¹ := by rw [h]
    rw [hw]
    group

/-- **The count of covers is `n!` times a trace.** The number of tuples `(a, b, τ₁, …, τₖ)` of
two permutations of `n` sheets and `k` transpositions with `a b a⁻¹ b⁻¹ τ₁ ⋯ τₖ = 1` is `n!`
times the trace of the `k`-th power of the sum over transpositions, acting on the functions that
are constant on conjugacy classes. -/
theorem coverCount_eq_trace (n k : ℕ) :
    (coverCount n k : ℚ) =
      (n.factorial : ℚ) * LinearMap.trace ℚ (classSpace n) (swapOpClass n ^ k) := by
  rw [trace_swapOpClass_pow_eq_trace_avg, factorial_mul_trace_avg, coverCount_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Fintype.sum_bijective (Inv.inv : Perm (Fin n) → Perm (Fin n)) inv_bijective _ _
    fun b => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  exact if_congr (cover_iff a b _) rfl rfl

/-- Without branch points the count is `n!` times the dimension of the space of functions that
are constant on conjugacy classes. That `coverCount n 0` is the number of commuting pairs of
permutations of `n` sheets is `coverCount_zero_eq_card_commute` in
`EuclideanWordHurwitzCountPairs`. -/
theorem coverCount_zero_eq (n : ℕ) :
    (coverCount n 0 : ℚ) = (n.factorial : ℚ) * (Module.finrank ℚ (classSpace n) : ℚ) := by
  have h := coverCount_eq_trace n 0
  rw [pow_zero, LinearMap.trace_one] at h
  exact h

end
end Theory.EuclideanWord.Hurwitz
