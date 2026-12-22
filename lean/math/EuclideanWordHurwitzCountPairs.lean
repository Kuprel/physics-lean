import math.EuclideanWordHurwitzCount
import math.EuclideanWordStrings

/-!
# Branched covers of the torus: the case without branch points

For `k = 0` the tuples counted by `coverCount n k` are the pairs of permutations of `n` sheets
with `a b a⁻¹ b⁻¹ = 1`, that is, the commuting pairs. This file compares the trace formula of
`EuclideanWordHurwitzCount` at `k = 0` with the count of commuting pairs in `EuclideanWordStrings`.

* `coverCount_zero_eq_card_commute`: `coverCount n 0` is the number of commuting pairs.
* `coverCount_zero_eq_partitions`: it equals `p(n) · n!`, with `p(n)` the number of partitions of
  `n`. This is `Strings.commuting_pairs`, which rests on Mathlib's count of the commuting pairs of
  a finite group by its conjugacy classes and on the cycle type of a permutation.
* `finrank_classSpace_eq_card_partition`: comparing with
  `coverCount n 0 = n! · dim (classSpace n)` gives `dim (classSpace n) = p(n)`.
* `finrank_classSpace_eq_card_diagrams`: the same dimension as the number of Young diagrams with
  `n` boxes.

Nothing here concerns covers with branch points (`k ≥ 1`).
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Equiv Finset

/-- Without branch points the count of covers is the number of commuting pairs of permutations
of the sheets. -/
theorem coverCount_zero_eq_card_commute (n : ℕ) :
    coverCount n 0 = Nat.card {p : Perm (Fin n) × Perm (Fin n) // Commute p.1 p.2} := by
  have hcomm : ∀ a b : Perm (Fin n), a * b * a⁻¹ * b⁻¹ = 1 ↔ a * b = b * a := fun a b => by
    constructor
    · intro h
      calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
        _ = b * a := by rw [h, one_mul]
    · intro h
      calc a * b * a⁻¹ * b⁻¹ = b * a * a⁻¹ * b⁻¹ := by rw [h]
        _ = 1 := by group
  have H : ∀ p : Perm (Fin n) × Perm (Fin n),
      p ∈ (univ.filter fun q : Perm (Fin n) × Perm (Fin n) => q.1 * q.2 = q.2 * q.1) ↔
        Commute p.1 p.2 := fun p =>
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  rw [Nat.subtype_card _ H]
  unfold coverCount
  refine Finset.card_nbij' (fun p => (p.1, p.2.1)) (fun q => (q.1, q.2, Fin.elim0)) ?_ ?_ ?_ ?_
  · intro p hp
    have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    rw [List.ofFn_zero, List.prod_nil, mul_one] at h
    exact Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomm p.1 p.2.1).mp h⟩)
  · intro q hq
    have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    have hprod : q.1 * q.2 * q.1⁻¹ * q.2⁻¹ *
        (List.ofFn (Fin.elim0 : Fin 0 → Perm (Fin n))).prod = 1 := by
      rw [List.ofFn_zero, List.prod_nil, mul_one]
      exact (hcomm q.1 q.2).mpr h
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i => i.elim0⟩⟩, hprod⟩)
  · intro p _
    have h : (Fin.elim0 : Fin 0 → Perm (Fin n)) = p.2.2 := Subsingleton.elim _ _
    show (p.1, p.2.1, (Fin.elim0 : Fin 0 → Perm (Fin n))) = p
    exact Prod.ext rfl (Prod.ext rfl h)
  · intro q _
    rfl

/-- Without branch points the count of covers is `p(n) · n!`, with `p(n)` the number of
partitions of `n`. -/
theorem coverCount_zero_eq_partitions (n : ℕ) :
    coverCount n 0 = Fintype.card (Nat.Partition n) * n.factorial := by
  rw [coverCount_zero_eq_card_commute, Strings.commuting_pairs]

/-- The functions of a permutation of `n` sheets that are constant on conjugacy classes form a
space of dimension `p(n)`, the number of partitions of `n`. -/
theorem finrank_classSpace_eq_card_partition (n : ℕ) :
    Module.finrank ℚ (classSpace n) = Fintype.card (Nat.Partition n) := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h1 := coverCount_zero_eq n
  rw [coverCount_zero_eq_partitions, Nat.cast_mul, mul_comm] at h1
  exact_mod_cast (mul_left_cancel₀ hn h1).symm

/-- The same dimension as a number of Young diagrams: the diagrams with `n` boxes, in the encoding
of `Strings.Diagram`, correspond to the partitions of `n` (`Strings.fiberEquiv`). -/
theorem finrank_classSpace_eq_card_diagrams (n : ℕ) :
    Module.finrank ℚ (classSpace n) =
      Nat.card {δ : Strings.Diagram // Strings.size δ = n} := by
  have e : {δ : Strings.Diagram // Strings.size δ = n} ≃ Nat.Partition n := Strings.fiberEquiv n
  rw [finrank_classSpace_eq_card_partition, Nat.card_congr e, Nat.card_eq_fintype_card]

end
end Theory.EuclideanWord.Hurwitz
