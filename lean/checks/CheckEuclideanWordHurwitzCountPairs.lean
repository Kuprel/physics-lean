import math.EuclideanWordHurwitzCountPairs

/-!
# Checks for the count of torus covers without branch points

The examples restate the results of `EuclideanWordHurwitzCountPairs`: the count at `k = 0` is the
number of commuting pairs of permutations, it equals `p(n) · n!`, and the space of class functions
has dimension `p(n)`, which is also the number of Young diagrams with `n` boxes. The last example
reads the dimension as the trace of the identity. The axiom reports cover the four results.
-/

open Theory.EuclideanWord.Hurwitz
open Equiv

/-- Without branch points the count is the number of commuting pairs. -/
example (n : ℕ) :
    coverCount n 0 = Nat.card {p : Perm (Fin n) × Perm (Fin n) // Commute p.1 p.2} :=
  coverCount_zero_eq_card_commute n

/-- It equals the number of partitions of `n` times `n!`. -/
example (n : ℕ) : coverCount n 0 = Fintype.card (Nat.Partition n) * n.factorial :=
  coverCount_zero_eq_partitions n

/-- The space of class functions has dimension the number of partitions of `n`. -/
example (n : ℕ) : Module.finrank ℚ (classSpace n) = Fintype.card (Nat.Partition n) :=
  finrank_classSpace_eq_card_partition n

/-- The same dimension, counted by the Young diagrams with `n` boxes. -/
example (n : ℕ) :
    Module.finrank ℚ (classSpace n) =
      Nat.card {δ : Theory.EuclideanWord.Strings.Diagram //
        Theory.EuclideanWord.Strings.size δ = n} :=
  finrank_classSpace_eq_card_diagrams n

/-- The trace of the zeroth power, the identity, is the number of partitions of `n`. -/
example (n : ℕ) :
    LinearMap.trace ℚ (classSpace n) (swapOpClass n ^ 0) = Fintype.card (Nat.Partition n) := by
  rw [pow_zero, LinearMap.trace_one]
  exact_mod_cast finrank_classSpace_eq_card_partition n

#print axioms coverCount_zero_eq_card_commute
#print axioms coverCount_zero_eq_partitions
#print axioms finrank_classSpace_eq_card_partition
#print axioms finrank_classSpace_eq_card_diagrams
